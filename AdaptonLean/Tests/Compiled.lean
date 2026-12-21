/-
Tests of the hash trie, the loop and the typecheck experiment (adapton-ml's test/test_adapton.ml, "hash tries" and
"loops as level trees", ported). Their programs hash symbols, which the kernel does not evaluate quickly, so they run
as compiled code: `adapton-lean test` (CI runs it), not as theorems (those are Tests/Kernel.lean).

Each test is a function of `()`, so that it runs when `adapton-lean test` calls it, not when the executable starts.
`all` lists them.
-/
import AdaptonLean.Experiments.Typecheck

-- (no closed-term extraction: it would run the tests when the executable starts)
set_option compiler.extract_closed false

namespace Adapton.Tests.Compiled
open Exp Adapton.Notation Adapton.HashTrie

def withLib (body : Exp) : Exp := lets (Lists.fns ++ HashTrie.fns ++ Loop.fns) body

def key (i : Nat) : Exp := txt s!"k{i}"
def keySym (i : Nat) : Sym := .text s!"k{i}"
def list : List Exp → Exp
  | [] => nil
  | x :: xs => cons x (list xs)

partial def toList : Value → List Value
  | .cons h t => h :: toList t
  | _ => []

def runT (e : Exp) : Except String (Value × State TreeGraph) := runWith TreeGraph 1000000000 e

/-- How many times the derivation evaluates a thunk whose name `p` accepts. -/
def evaluations (s : State TreeGraph) (p : Sym → Bool) : Nat :=
  (s.deriv.rules.filter fun r => match r with | .evaluate n => p n | _ => false).length

def isTagOf (name tag : String) : Sym → Bool
  | .call (.text n) (.tag _ (.text t)) => n == name && t == tag
  | _ => false

/-- A Lehmer generator, as Fumola's randomInput. -/
def lehmer (s : Nat) : Nat := (s * 48271 % 4294967296) % 2147483647

/-- A hash trie agrees with an association list over versions of adds and removes: every key found, the size, and
the bindings, at each checkpoint. -/
def trieAgrees (_ : Unit) : Except String Bool := do
  let univ := 40
  -- (the ops: version, key, value or removal; and the reference after each)
  let init : List (Nat × Nat × Option Nat) × Nat × List (List (Nat × Nat)) := ([], 7, [])
  let (ops, _, refs) := (List.range 160).foldl (fun (acc : List (Nat × Nat × Option Nat) × Nat × List (List (Nat × Nat))) vn =>
    let (ops, s, refs) := acc
    let s1 := lehmer s; let s2 := lehmer s1
    let k := s1 % univ
    let op : Option Nat := if s2 % 4 == 0 then Option.none else Option.some (vn + 1)
    let ref := match refs with | r :: _ => r | [] => []
    let ref' := (ref.filter (·.1 != k)) ++ (match op with | Option.some x => [(k, x)] | Option.none => [])
    (ops ++ [(vn + 1, k, op)], s2, ref' :: refs)) init
  let refs := refs.reverse
  let opExp : Nat × Nat × Option Nat → Exp := fun (vn, k, op) =>
    tup [symCall (txt "v") (n vn), key k, match op with | Option.some x => some (n x) | Option.none => none, bool (vn % 40 == 0)]
  let prog := withLib <| lets
    [ ("finds", rfn "finds" ["m", "i"] (ite (lt (v "i") (n univ))
        (lets [("r", ap (v "trieFind") [v "m", symOf (prim .textCat (txt "k") (v "i"))])]
          (cons (v "r") (ap (v "finds") [v "m", add (v "i") (n 1)]))) nil)),
      ("go", rfn "go" ["m", "ops"] (caseList (v "ops") nil "op" "rest"
        (destr ["name", "k", "x", "check"] (v "op")
          (lets [("m2", caseOpt (v "x") (ap (v "trieRemove") [v "m", v "name", v "k"]) "y" (ap (v "trieAdd") [v "m", v "name", v "k", v "y"])),
                 ("out", ite (v "check") (some (tup [ap (v "finds") [v "m2", n 0], ap (v "trieSize") [v "m2"], ap (v "trieBindings") [v "m2"]])) none)]
            (cons (v "out") (ap (v "go") [v "m2", v "rest"])))))) ]
    (ap (v "go") [ap (v "trieEmpty") [txt "m", n (depthFor 20)], list (ops.map opExp)])
  let (res, _) ← runT prog
  let outs := toList res
  let mut ok := outs.length == ops.length
  for (o, r, (vn, _, _)) in outs.zip (refs.zip ops) do
    if vn % 40 == 0 then
      match o with
      | .some (.pair fs (.pair (.nat size) bs)) =>
        let finds := toList fs
        let wantFinds := (List.range univ).map fun i => match r.lookup i with | Option.some x => Value.some (.nat x) | Option.none => Value.none
        let gotBs := (toList bs).filterMap fun (b : Value) => match b with | Value.pair (.sym k) (.nat x) => Option.some (k.print, x) | _ => Option.none
        let wantBs := r.map fun (k, x) => (s!"k{k}", x)
        ok := ok && finds.length == univ && (finds.zip wantFinds).all (fun (a, b) => a == b) && size == r.length
          && gotBs.length == wantBs.length && wantBs.all (gotBs.contains ·)
      | _ => ok := false
  pure ok

/-- A trie's shape is its keys': the same keys added in either order give the same bindings, in the same order. -/
def trieShape (_ : Unit) : Except String Bool := do
  let build (tag : String) (ks : List Nat) : Exp :=
    ks.foldl (fun m k => ap (v "trieAdd") [m, symCall (txt tag) (key k), key k, n k]) (ap (v "trieEmpty") [txt tag, n 5])
  let ks := List.range 100
  let (res, _) ← runT (withLib (pair (ap (v "trieBindings") [build "a" ks]) (ap (v "trieBindings") [build "b" ks.reverse])))
  match res with
  | .pair a b => pure (a == b && (toList a).length == 100)
  | _ => pure false

/-- The depth: at most two keys a leaf, more than one. -/
def trieDepth (_ : Unit) : Bool := let d := depthFor 1000; 1000 ≤ 2 * 2 ^ d && 1000 > 2 ^ d

/-- A remove keeps the path: the key is gone, the size one less, the other keys found. -/
def trieRemove (_ : Unit) : Except String Bool := do
  let prog := withLib <| lets
    [ ("m", (List.range 40).foldl (fun m i => ap (v "trieAdd") [m, symCall (txt "v") (key i), key i, n i]) (ap (v "trieEmpty") [txt "m", n 6])),
      ("m2", ap (v "trieRemove") [v "m", txt "r", key 7]) ]
    (tup [ap (v "trieFind") [v "m2", key 7], ap (v "trieFind") [v "m2", key 8], ap (v "trieSize") [v "m"], ap (v "trieSize") [v "m2"]])
  let (res, _) ← runT prog
  pure (res == .pair Value.none (.pair (Value.some (.nat 8)) (.pair (.nat 40) (.nat 39))))

/-- The size's readers are signaled only when it changes: a value changed does not re-run them, a key added does. -/
def trieSizeReaders (_ : Unit) : Except String Bool := do
  let sizeOf := fn ["m"] (ap (v "trieSize") [v "m"])
  let prog := withLib <| lets
    [ ("sizeOf", sizeOf),
      ("base", (List.range 20).foldl (fun m i => ap (v "trieAdd") [m, symCall (txt "v") (key i), key i, n i]) (ap (v "trieEmpty") [txt "m", n 4])),
      ("last", fn ["k", "x"] (ap (v "trieAdd") [v "base", txt "last", v "k", v "x"])),
      ("m", ap (v "last") [key 3, n 300]),
      ("a", memo (txt "size") "sizeOf" (v "m")),
      ("_", ap (v "last") [key 3, n 301]),
      ("b", memo (txt "size") "sizeOf" (v "m")),
      ("_", ap (v "last") [key 99, n 1]) ]
    (tup [v "a", v "b", memo (txt "size") "sizeOf" (v "m")])
  let (res, s) ← runT prog
  pure (res == .pair (.nat 20) (.pair (.nat 20) (.nat 21)) && evaluations s (· == .text "size") == 2)

/-- Changing one value re-runs that key's lookup alone: a chain of versions, one key each, each key looked up in the
last; one value changed, and one lookup re-runs. -/
def trieOneLookup (_ : Unit) : Except String Bool := do
  let cnt := 60
  let build (changed : Option Nat) : Exp :=
    (List.range cnt).foldl (fun m i => ap (v "trieAdd") [m, symCall (txt "v") (key i), key i, n (if changed == Option.some i then i + 1000 else i)])
      (ap (v "trieEmpty") [txt "m", n (depthFor cnt)])
  let looks (m : Exp) : Exp := lett "$m" m (list ((List.range cnt).map fun i =>
    memo (symCall (txt "look") (key i)) "look" (pair (v "$m") (key i))))
  let prog := withLib <| lets
    [ ("look", fn ["a"] (ap (v "trieFind") [fst (v "a"), snd (v "a")])),
      ("before", looks (build Option.none)) ]
    (pair (v "before") (looks (build (Option.some 23))))
  let (res, s) ← runT prog
  match res with
  | .pair b a =>
    let bs := toList b; let as_ := toList a
    pure (as_.length == cnt && as_[23]? == Option.some (Value.some (.nat 1023))
      && (List.range cnt).all (fun i => i == 23 || as_[i]? == bs[i]?)
      && evaluations s (fun nm => match nm with | .call (.text "look") _ => true | _ => false) == cnt + 1)
  | _ => pure false

/-- A loop over `cnt` steps with symbols `s0, s1, ...`, inputs `0, 1, ...`, then step `at` given `x`: the value before
and after, and the run's state. -/
def loopRun (name : String) (k cnt at_ x : Nat) (step : Exp) : Except String (Value × State TreeGraph) :=
  let items := list ((List.range cnt).map fun i => pair (txt s!"s{i}") (n i))
  runT <| withLib <| lets
    [ ("step", step),
      ("lp", ap (v "loopMake") [txt name, n k, items, n 0, v "step"]),
      ("a", ap (v "loopRun") [v "lp"]),
      ("lp2", ap (v "loopReplace") [v "lp", n at_, n x]) ]
    (tup [v "a", ap (v "loopRun") [v "lp2"], ap (v "loopChunkCount") [v "lp"]])

def addStep : Exp := fn ["before", "s", "x"] (add (get (v "before")) (v "x"))
def parityStep : Exp := fn ["before", "s", "x"] (prim .mod (add (get (v "before")) (v "x")) (n 2))

/-- A loop: running sums, one step changed, repaired along its paths: every step after it re-runs, none before. -/
def loopSums (_ : Unit) : Except String Bool := do
  let cnt := 400
  let (res, s) ← loopRun "sums" 0 cnt 300 0 addStep
  let steps := evaluations s (isTagOf "sums" "step")
  let nodes := evaluations s (isTagOf "sums" "node")
  pure (res == .pair (.nat (cnt * (cnt - 1) / 2)) (.pair (.nat (cnt * (cnt - 1) / 2 - 300)) (.nat cnt))
    && steps == cnt + (cnt - 300) && nodes - cnt < 80)

/-- A chunked loop (k = 3): the same sums, about one chunk per 8 steps, the edited chunk re-run whole. -/
def loopChunked (_ : Unit) : Except String Bool := do
  let cnt := 400
  let (res, s) ← loopRun "chunky" 3 cnt 300 0 addStep
  match res with
  | .pair a (.pair b (.nat chunks)) =>
    let reran := evaluations s (isTagOf "chunky" "step") - chunks
    pure (a == .nat (cnt * (cnt - 1) / 2) && b == .nat (cnt * (cnt - 1) / 2 - 300)
      && chunks > cnt / 20 && chunks < cnt / 4 && reran ≥ 1 && reran ≤ chunks)
  | _ => pure false

/-- A step whose value is unchanged stops the repair: only that step re-runs. -/
def loopParity (_ : Unit) : Except String Bool := do
  let cnt := 400
  let (res, s) ← loopRun "parity" 0 cnt 200 202 parityStep
  match res with
  | .pair a (.pair b _) => pure (a == b && evaluations s (isTagOf "parity" "step") == cnt + 1)
  | _ => pure false

/-- The typecheck experiment's outputs are the statics from scratch of the program as edited so far, in both shapes,
chunked and not; and an edit re-checks at most a_i and b_i. -/
def typecheckRight (large : Bool) (count k : Nat) (_ : Unit) : Except String Bool := do
  let edits : List (Nat × String) := [(0, "same"), (0, "new"), (0, "orig"), (count / 2, "new"), (count / 2, "orig"), (count - 1, "same"), (count - 1, "new")]
  let parsed := edits.filterMap fun (i, kind) => (Typecheck.editExp i kind).map (2 * i, ·)
  let (res, s) ← runT (Typecheck.prog large count k parsed)
  let outs := (toList res).map fun o => (toList o).filterMap fun c => match c with | .nat x => Option.some x | _ => Option.none
  let defs0 := Typecheck.program large count
  let (_, wants) := parsed.foldl (fun (defs, acc) (j, e) =>
    let defs' := defs.set j ((defs.getD j ("", .int 0)).1, e); (defs', acc ++ [Typecheck.statics defs'])) (defs0, [Typecheck.statics defs0])
  let checks := evaluations s (fun nm => match nm with | .text t => t.startsWith "check-" | _ => false)
  pure (outs == wants && checks ≤ 2 * count + 2 * parsed.length)

/-- Repeated outer operations must leave exactly the reader and root dependencies. -/
private def liveGraph (mode : RunMode) : Except String Bool := do
  let x := txt "input"
  let t := txt "reader"
  let root := txt "root"
  let mut st : State TreeGraph := {mode}
  for op in [put x (n 0), put t (thunk (get x)), put root (thunk (force t))] do
    let (_, next) ← (eval 100000 [] op).run st
    st := next
  for i in [:101] do
    let (_, changed) ← (eval 100000 [] (poke x (n i))).run st
    let (got, checked) ← (eval 100000 [] (get x)).run changed
    let (v, next) ← (eval 100000 [] (force root)).run checked
    let h := next.history
    unless got == .nat i && v == .nat i && h.events.isEmpty && h.nodes.isEmpty &&
        h.edges.isEmpty && h.checkpoints.isEmpty && next.g.edges.size == 2 &&
        next.g.edges.toList.all (fun e => e.2.source.isSome) do return false
    st := next
  let (_, recorded) ← runWith TreeGraph 100000 (put x (n 0))
  return recorded.g.edges.size == 1 && !recorded.history.events.isEmpty

/-- Every test, with its name. -/
def all : List (String × (Unit → Except String Bool)) :=
  [ ("timing keeps only thunk dependencies", fun _ => liveGraph .timing),
    ("counted performance keeps only thunk dependencies", fun _ => liveGraph .performance),
    ("a hash trie agrees with an association list over versions of adds and removes", trieAgrees),
    ("a hash trie's shape is its keys', whatever the order", trieShape),
    ("a hash trie's depth: at most two keys a leaf", fun u => .ok (trieDepth u)),
    ("a hash trie: a remove keeps the path", trieRemove),
    ("a hash trie's size: read in one get, its readers signaled only when it changes", trieSizeReaders),
    ("a hash trie: changing one value re-runs that key's lookup alone", trieOneLookup),
    ("a loop: running sums, one step changed, repaired along its paths", loopSums),
    ("a chunked loop (k = 3): the same sums, fewer thunks, the edited chunk re-run whole", loopChunked),
    ("a loop: a step whose value is unchanged stops the repair", loopParity),
    ("typecheck, small, K = 0: every output right", typecheckRight false 8 0),
    ("typecheck, large, K = 2: every output right", typecheckRight true 20 2) ]

end Adapton.Tests.Compiled
