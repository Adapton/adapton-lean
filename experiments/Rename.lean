import AdaptonLean

/- The refactoring updates source inputs on the host. All checks, memo calls,
   loop replacements, demands and observations run in Adapton's calculus. -/
open Adapton Adapton.Exp Adapton.Notation

structure Source where
  name : Nat
  tag : Nat
  left : Nat := 0
  right : Nat := 0
  deriving Inhabited, BEq

def parseDef (j : Nat) (term : String) : Source :=
  match term.splitOn "." with
  | ["I"] => {name := j+1, tag := 0}
  | ["F"] => {name := j+1, tag := 1}
  | [a,b] => ⟨j+1,2,a.toNat!+1,b.toNat!+1⟩
  | _ => panic! "invalid term"

def slot (j : Nat) := txt s!"slot{j}"

-- Resolve the spelling at input construction. Keep the spelling in the memo
-- argument so that changing a use invalidates the enclosing expression.
def sourceInput (defs : Array Source) (d : Source) : Exp :=
  let operand (x : Nat) :=
    pair (slot (defs.findIdx (·.name == x))) (n x)
  pair (n d.name) (pair (n d.tag) (pair (operand d.left) (operand d.right)))

def renameFns : List (String × Exp) :=
  [("cost", fn ["use"] (lets
      [("dest", pointer (symCall (txt "rename") (symTag (fst (v "use")) (txt "value")))),
       ("result", get (v "dest"))]
      (ite (eq (fst (v "result")) (snd (v "use")))
        (ite (eq (snd (v "result")) (n 100)) (n 1) (n 0)) (n 1000)))),
   ("checkRhs", fn ["rhs"]
     (ite (eq (fst (v "rhs")) (n 0)) (n 0)
       (ite (eq (fst (v "rhs")) (n 1)) (n 100)
         (lets [("lhs", ap (v "cost") [fst (snd (v "rhs"))]),
                ("rhsCost", ap (v "cost") [snd (snd (v "rhs"))])]
           (add (v "lhs") (v "rhsCost")))))),
   ("renameStep", fn ["before","s","input"]
     (pair (fst (v "input")) (memo (symTag (v "s") (txt "check")) "checkRhs" (snd (v "input"))))),
   ("observe", rfn "observe" ["cells","inputs"] (caseList (v "cells") nil "c" "cs"
     (caseList (v "inputs") nil "d" "ds"
       (lets [("result", get (v "c")), ("args", snd (snd (v "d")))]
         (cons (fst (v "result")) (cons (snd (fst (v "args"))) (cons (snd (snd (v "args")))
           (cons (snd (v "result")) (ap (v "observe") [v "cs",v "ds"])))))))))]

def renameProg (terms : List String) (k : Nat) (edits : List Nat) : Exp := Id.run do
  let mut defs := (terms.zipIdx.map fun (s,i) => parseDef i s).toArray
  let items := defs.toList.zipIdx.foldr (fun (d,i) acc =>
    cons (pair (slot i) (sourceInput defs d)) acc) nil
  let mut bindings := Lists.fns ++ Loop.fns ++ renameFns ++
    [("lp", ap (v "loopMake") [txt "rename", n k, items, pair (n 0) (n 0), v "renameStep"])]
  let mut outputs := []
  for turn in [:edits.length+1] do
    if turn > 0 then
      let target := edits[turn-1]!
      let old := defs[target]!.name
      let change := fun x => if x == old then defs.size+turn else x
      let prev := defs
      defs := defs.map fun d => { d with name := change d.name, left := change d.left, right := change d.right }
      for j in [:defs.size] do
        if defs[j]! != prev[j]! then
          bindings := bindings ++ [("lp", ap (v "loopReplace") [v "lp", n j, sourceInput defs defs[j]!])]
    let label := s!"out{turn}"
    bindings := bindings ++ [("_", ap (v "loopRun") [v "lp"]),
      (label, ap (v "observe") [Loop.lpValues (v "lp"), Loop.lpInputs (v "lp")])]
    outputs := v label :: outputs
  return lets bindings (outputs.foldl (fun acc e => cons e acc) nil)

partial def numbers : Value → List Nat
  | .cons (.nat k) t => k :: numbers t
  | _ => []

partial def emitRows : Value → IO Unit
  | .cons row rest => do
    IO.println ("OUT [" ++ ",".intercalate ((numbers row).map toString) ++ "]")
    emitRows rest
  | _ => pure ()

def main (args : List String) : IO UInt32 := do
  let [spec,k,edits,path] := args | return 2
  let p := renameProg (spec.splitOn ",") k.toNat! ((edits.splitOn ",").map String.toNat!)
  match runWith TreeGraph 1000000000 p with
  | .error msg => IO.eprintln msg; return 1
  | .ok (value,s) =>
    emitRows value
    IO.FS.writeFile path s.history.json
    return 0
