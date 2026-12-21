import AdaptonLean

/- Only x is read in SCOPE.md. Keep its binder and type in the loop.
   All dynamic decisions and reads run in the Adapton evaluator. -/
open Adapton Adapton.Exp Adapton.Notation

def result (ctx tag a b code : Exp) : Exp :=
  pair ctx (pair tag (pair a (pair b code)))

def initial := result (pair (n 0) (n 0)) (n 0) (n 0) (n 0) (n 0)

def stepFn : Exp :=
  let t := v "tag"
  let ctx := v "ctx"
  let target := fst ctx
  let ty := snd ctx
  let cost := ite (eq ty (n 1)) (n 0) (n 1)
  let readCode := ite (eq target (n 0)) (n 301) (ite (eq ty (n 2)) (n 100) (n 0))
  let cases : List (Nat × Exp) := [
    (1, result (pair t (n 1)) t (n 0) (n 0) (n 0)),
    (2, result (pair t (n 1)) t (n 0) (n 0) (n 0)),
    (3, result (pair (n 2) (n 2)) t (n 0) (n 0) (n 100)),
    (4, result ctx t target target (add cost cost)),
    (5, result (pair (n 3) (n 1)) t target (n 0) cost),
    (6, result ctx t target (n 0) readCode)]
  fn ["before","s","tag"] (lets [("ctx", fst (get (v "before")))]
    (cases.foldr (fun (i,e) acc => ite (eq t (n i)) e acc)
      (result ctx t (n 0) (n 0) (n 0))))

def observeFn : Exp :=
  let w := v "w"
  let rest := ap (v "observe") [v "cs"]
  rfn "observe" ["cells"] (caseList (v "cells") nil "c" "cs"
    (lets [("w", snd (get (v "c")))]
      (cons (fst w) (cons (fst (snd w))
        (cons (fst (snd (snd w))) (cons (snd (snd (snd w))) rest))))))

def scopeProg (states : List String) (k : Nat) : Exp := Id.run do
  let tags := fun (s : String) => s.toList.map fun c => c.toNat - '0'.toNat
  let mut prev := tags states.head!
  let items := prev.zipIdx.foldr (fun (d,i) acc =>
    cons (pair (txt s!"slot{i}") (n d)) acc) nil
  let mut bindings := Lists.fns ++ Loop.fns ++
    [("observe", observeFn), ("step", stepFn),
     ("lp", ap (v "loopMake") [txt "scope", n k, items, initial, v "step"])]
  let mut outputs := []
  for (state,turn) in states.zipIdx do
    let next := tags state
    for ((old,d),i) in (prev.zip next).zipIdx do
      if old != d then
        bindings := bindings ++ [("lp", ap (v "loopReplace") [v "lp", n i, n d])]
    prev := next
    let label := s!"out{turn}"
    bindings := bindings ++ [("_", ap (v "loopRun") [v "lp"]),
      (label, ap (v "observe") [Loop.lpValues (v "lp")])]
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
  let [spec,k,path] := args | return 2
  let p := scopeProg (spec.splitOn ",") k.toNat!
  match runWith TreeGraph 1000000000 p with
  | .error msg => IO.eprintln msg; return 1
  | .ok (value,s) =>
    emitRows value
    IO.FS.writeFile path s.history.json
    return 0
