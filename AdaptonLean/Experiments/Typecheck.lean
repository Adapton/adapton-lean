/-
adapton-consensus's second experiment, `typecheck`, in the core calculus: a toy version of Hazel report 98's (the
statics of a program of top-level definitions kept up to date across edits to one definition at a time), following
adapton-consensus's drivers/ocaml/typecheck.ml effect for effect.

The language: definitions `x = e`, in order, each seeing the ones before it.

  e ::= n | f | x | e + e | e - e | e * e | e > e | if e then e else e        (n an integer, f a float)
  types: Int 0 | Float 1 | Bool 2 | Unknown 3 (a variable not yet defined)

An expression is a value: `(0, n)` an integer, `(1, 15)` the float 1.5 (no float's value matters to a type), `(2, x)` a
variable, `(3, (op, (a, b)))` arithmetic, `(4, (a, b))` a comparison, `(5, (c, (a, b)))` a conditional.

The incremental program: the context is a hash trie (Lib/HashTrie.lean), keys the variables, values their types, the
version after definition `x` named `ctx-x`; the definitions are the steps of a loop (Lib/Loop.lean), chunked at whole level
K; each definition's check is a thunk of its own, `check-x`, given the version before it, which looks up each variable
its definition uses by projected gets; the step puts the errors in the cell `errors(x)` and adds `x` to the trie.

The file, in order: the toy language's expressions (`E`), the program and its edits; the checker and the incremental
program, as calculus functions (`fns`) and the experiment (`prog`), which Main.lean's `typecheck` command runs; and the
statics from scratch (`statics`), which Tests/Compiled.lean checks the outputs against.
-/
import AdaptonLean.Lib.HashTrie
import AdaptonLean.Lib.Loop

namespace Adapton.Typecheck
open Exp Adapton.Notation Adapton.HashTrie

/-! ## Expressions, as the program builds them -/

inductive E where
  | int (i : Nat)
  | float
  | var (x : String)
  | bin (op : String) (a b : E)
  | gt (a b : E)
  | ite (c a b : E)

def E.toExp : E → Exp
  | .int i => pair (n 0) (n i)
  | .float => pair (n 1) (n 15)
  | .var x => pair (n 2) (txt x)
  | .bin op a b => pair (n 3) (tup [txt op, a.toExp, b.toExp])
  | .gt a b => pair (n 4) (pair a.toExp b.toExp)
  | .ite c a b => pair (n 5) (tup [c.toExp, a.toExp, b.toExp])

/-- `b_i`'s definition: small, `a_i + b_{i-1}`; large, six conditional terms over them, summed. -/
def bBody (large : Bool) (i : Nat) : E :=
  let a := E.var s!"a{i}"
  let prev := if i == 0 then E.int 0 else E.var s!"b{i - 1}"
  if !large then .bin "+" a prev
  else
    let term (j : Nat) := E.ite (.gt a (.int j)) (.bin "-" (.bin "*" a (.int (j + 2))) prev) (.bin "+" prev (.int j))
    [1, 2, 3, 4, 5].foldl (fun acc j => .bin "+" acc (term j)) (term 0)

def program (large : Bool) (count : Nat) : List (String × E) :=
  (List.range (2 * count)).map fun j =>
    let i := j / 2
    if j % 2 == 0 then (s!"a{i}", .int i) else (s!"b{i}", bBody large i)

/-- An edit to `a_i`: `same` keeps its type (`i + 1000`), `new` makes it a Float (1.5), `orig` puts back `i`. -/
def editExp (i : Nat) : String → Option E
  | "same" => some (.bin "+" (.int i) (.int 1000))
  | "new" => some .float
  | "orig" => some (.int i)
  | _ => none

/-! ## The checker and the incremental program -/

def tyArith (t : Exp) : Exp := or_ (eq t (n 1)) (eq t (n 2))
def ifn (c : Exp) : Exp := ite c (n 1) (n 0)

def fns : List (String × Exp) :=
  [ -- (a variable's type in the lookups made: the trie's answer, an option, or none for a variable not looked up)
    ("tcLook", rfn "tcLook" ["found", "x"] (caseList (v "found") none "h" "t"
      (ite (eq (fst (v "h")) (v "x")) (snd (v "h")) (ap (v "tcLook") [v "t", v "x"])))),
    -- (a definition's type and errors)
    ("tcCheck", rfn "tcCheck" ["found", "e"] (lets [("tag", fst (v "e")), ("b", snd (v "e"))]
      (ite (eq (v "tag") (n 0)) (pair (n 0) (n 0))
      (ite (eq (v "tag") (n 1)) (pair (n 1) (n 0))
      (ite (eq (v "tag") (n 2))
        (caseOpt (ap (v "tcLook") [v "found", v "b"]) (pair (n 3) (n 1)) "t" (pair (v "t") (n 0)))
      (ite (eq (v "tag") (n 5))
        (destr ["c", "x", "y"] (v "b")
          (lets [("rc", ap (v "tcCheck") [v "found", v "c"]), ("rx", ap (v "tcCheck") [v "found", v "x"]),
                 ("ry", ap (v "tcCheck") [v "found", v "y"]),
                 ("tc", fst (v "rc")), ("tx", fst (v "rx")), ("ty", fst (v "ry"))]
            (pair (ite (eq (v "tx") (n 3)) (v "ty") (v "tx"))
              (add (add (add (snd (v "rc")) (snd (v "rx"))) (snd (v "ry")))
                (add (ifn (or_ (eq (v "tc") (n 0)) (eq (v "tc") (n 1))))
                  (ifn (and_ (not_ (eq (v "tx") (v "ty"))) (and_ (not_ (eq (v "tx") (n 3))) (not_ (eq (v "ty") (n 3)))))))))))
        -- (arithmetic, 3, and a comparison, 4: the operands are the last two of the body)
        (lets [("ops", ite (eq (v "tag") (n 3)) (snd (v "b")) (v "b")),
               ("rx", ap (v "tcCheck") [v "found", fst (v "ops")]), ("ry", ap (v "tcCheck") [v "found", snd (v "ops")])]
          (pair (ite (eq (v "tag") (n 3)) (n 0) (n 2))
            (add (add (snd (v "rx")) (snd (v "ry"))) (add (ifn (tyArith (fst (v "rx")))) (ifn (tyArith (fst (v "ry")))))))))))))),
    ("tcMem", rfn "tcMem" ["l", "x"] (caseList (v "l") (bool false) "h" "t"
      (ite (eq (v "h") (v "x")) (bool true) (ap (v "tcMem") [v "t", v "x"])))),
    -- (the variables an expression uses, once each, newest first)
    ("tcVarsGo", rfn "tcVarsGo" ["acc", "e"] (lets [("tag", fst (v "e")), ("b", snd (v "e"))]
      (ite (le (v "tag") (n 1)) (v "acc")
      (ite (eq (v "tag") (n 2)) (ite (ap (v "tcMem") [v "acc", v "b"]) (v "acc") (cons (v "b") (v "acc")))
      (ite (eq (v "tag") (n 5))
        (ap (v "tcVarsGo") [ap (v "tcVarsGo") [ap (v "tcVarsGo") [v "acc", tupAt (v "b") 0 3], tupAt (v "b") 1 3], tupAt (v "b") 2 3])
        (lets [("ops", ite (eq (v "tag") (n 3)) (snd (v "b")) (v "b"))]
          (ap (v "tcVarsGo") [ap (v "tcVarsGo") [v "acc", fst (v "ops")], snd (v "ops")]))))))),
    ("tcFindAll", rfn "tcFindAll" ["trie", "xs"] (caseList (v "xs") nil "x" "rest"
      (lets [("r", ap (v "trieFind") [v "trie", v "x"])] (cons (pair (v "x") (v "r")) (ap (v "tcFindAll") [v "trie", v "rest"]))))),
    -- (a definition's check: each variable it uses looked up in the version before it, in the order first used)
    ("tcCheckDef", fn ["a"] (destr ["trie", "e"] (v "a")
      (lets [("found", ap (v "tcFindAll") [v "trie", ap (v "revOnto") [ap (v "tcVarsGo") [nil, v "e"], nil]])]
        (ap (v "tcCheck") [v "found", v "e"])))),
    ("tcVersion", fn ["depth", "x"] (lets [("nm", prim .textCat (txt "ctx-") (v "x"))]
      (tup [v "nm", v "depth", pointer (symCall (v "nm") (txt "/"))]))),
    -- (a loop step: the version before, the check, the errors, the new version)
    ("tcStep", fn ["before", "s", "xe"] (destr ["x", "e"] (v "xe")
      (lets [("prev", get (v "before")),
             ("te", memo (prim .textCat (txt "check-") (v "x")) "tcCheckDef" (pair (v "prev") (v "e"))),
             ("_", put (pointer (symCall (txt "errors") (v "x"))) (snd (v "te"))),
             ("_", ap (v "trieAdd") [v "prev", prim .textCat (txt "ctx-") (v "x"), v "x", fst (v "te")])]
        (ap (v "tcVersion") [mDepth (v "prev"), v "x"])))),
    -- (the context after the last definition, and each definition's errors, read through the graph)
    ("tcCodes", rfn "tcCodes" ["last", "inputs"] (caseList (v "inputs") nil "xe" "rest"
      (lets [("t", caseOpt (ap (v "trieFind") [v "last", fst (v "xe")]) (n 3) "t" (v "t")),
             ("errs", get (pointer (symCall (txt "errors") (fst (v "xe"))))),
             ("code", add (prim .mul (n 100) (v "t")) (v "errs"))]
        (cons (v "code") (ap (v "tcCodes") [v "last", v "rest"]))))),
    ("tcOut", fn ["lp"] (lets [("last", get (ap (v "loopValueAfter") [v "lp", sub (ap (v "len") [Loop.lpInputs (v "lp")]) (n 1)]))]
      (ap (v "tcCodes") [v "last", Loop.lpInputs (v "lp")]))) ]

/-- The experiment, as typecheck.ml's `history` mode runs it: the program set up and checked, then each edit made and
repaired. Its value is the outputs (each definition's type's code times 100 plus its errors) after the first run and
after each repair, in order. -/
def prog (large : Bool) (count k : Nat) (edits : List (Nat × E)) (depth : Option Nat := none) : Exp :=
  let defs := program large count
  let d := depth.getD (depthFor defs.length)
  let input (x : String) (e : E) : Exp := pair (txt x) e.toExp
  let items := defs.foldr (fun (x, e) acc => cons (pair (txt ("def-" ++ x)) (input x e)) acc) nil
  let editList := edits.foldr (fun (j, e) acc =>
    cons (pair (n j) (input (defs.getD j ("", .int 0)).1 e)) acc) nil
  lets (Lists.fns ++ HashTrie.fns ++ Loop.fns ++ fns) <|
  lets
    [ ("empty", ap (v "trieEmpty") [txt "ctx", n d]),
      ("lp", ap (v "loopMake") [txt "defs", n k, items, v "empty", v "tcStep"]),
      ("_", ap (v "loopRun") [v "lp"]),
      ("o0", ap (v "tcOut") [v "lp"]),
      ("edits", rfn "edits" ["lp", "es"] (caseList (v "es") nil "ed" "rest"
        (lets [("lp2", ap (v "loopReplace") [v "lp", fst (v "ed"), snd (v "ed")]),
               ("_", ap (v "loopRun") [v "lp2"]),
               ("o", ap (v "tcOut") [v "lp2"])]
          (cons (v "o") (ap (v "edits") [v "lp2", v "rest"]))))) ] <|
  cons (v "o0") (ap (v "edits") [v "lp", editList])

/-! ## The statics from scratch, for the tests -/

/-- A definition's type and errors from scratch (typecheck_ref.py's), for the tests. -/
def checkE (ctx : List (String × Nat)) : E → Nat × Nat
  | .int _ => (0, 0)
  | .float => (1, 0)
  | .var x => match ctx.lookup x with | Option.some t => (t, 0) | Option.none => (3, 1)
  | .bin _ a b =>
    let (ta, ea) := checkE ctx a; let (tb, eb) := checkE ctx b
    (0, ea + eb + (if ta == 1 || ta == 2 then 1 else 0) + (if tb == 1 || tb == 2 then 1 else 0))
  | .gt a b =>
    let (ta, ea) := checkE ctx a; let (tb, eb) := checkE ctx b
    (2, ea + eb + (if ta == 1 || ta == 2 then 1 else 0) + (if tb == 1 || tb == 2 then 1 else 0))
  | .ite c a b =>
    let (tc, ec) := checkE ctx c; let (ta, ea) := checkE ctx a; let (tb, eb) := checkE ctx b
    (if ta == 3 then tb else ta,
     ec + ea + eb + (if tc == 0 || tc == 1 then 1 else 0) + (if ta != tb && ta != 3 && tb != 3 then 1 else 0))

/-- The outputs from scratch: each definition's type's code times 100 plus its errors. -/
def statics (defs : List (String × E)) : List Nat :=
  (defs.foldl (fun (ctx, out) (x, e) => let (t, er) := checkE ctx e; ((x, t) :: ctx, out ++ [100 * t + er])) ([], [])).2

end Adapton.Typecheck
