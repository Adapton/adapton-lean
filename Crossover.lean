import AdaptonLean

open Adapton Adapton.Exp Adapton.Notation

-- Both strategies run this same stable merge in the object language.
def mergeFn : Exp :=
  rfn "merge" ["a", "b"] <|
    caseList (v "a") (v "b") "x" "xs" <|
      caseList (v "b") (v "a") "y" "ys" <|
        ite (le (v "x") (v "y"))
          (cons (v "x") (ap (v "merge") [v "xs", v "b"]))
          (cons (v "y") (ap (v "merge") [v "a", v "ys"]))

def cellName (i : Nat) := txt s!"x{i}"
def nodeName (i : Nat) := txt s!"t{i}"

-- Generate a balanced sort over 2^depth integers. Below eight elements
-- merge directly. At and above eight reuse named subtrees on the DCG side.
def tree (xs : Array Nat) (dcg : Bool) (lo id : Nat) : Nat → Exp
  | 0 => cons (if dcg then get (cellName lo) else n xs[lo]!) nil
  | d+1 =>
    let body := ap (v "merge") [tree xs dcg lo (2*id) d, tree xs dcg (lo+2^d) (2*id+1) d]
    if dcg && d >= 2 then force (put (nodeName id) (thunk body)) else body

def trial (depth seed edits : Nat) (dcg : Bool) : Exp × List (List Nat) := Id.run do
  let size := 2^depth
  let mut state := seed
  let mut xs := #[]
  for _ in [:size] do
    state := state * 48271 % 2147483647
    xs := xs.push (state + 16)
  let mut setup := []
  if dcg then
    for i in [:size] do
      setup := ("_", put (cellName i) (n xs[i]!)) :: setup
  let mut outputs := [tree xs dcg 0 1 depth]
  let mut expected := [xs.toList.mergeSort]
  for i in [:edits] do
    let p := (11 + 37*i) % size
    xs := xs.set! p (15-i)
    let out := if dcg then lett "_" (poke (cellName p) (n (15-i))) (force (nodeName 1))
               else tree xs false 0 1 depth
    outputs := out :: outputs
    expected := xs.toList.mergeSort :: expected
  return (lett "merge" mergeFn (lets setup (outputs.foldl (fun t x => cons x t) nil)), expected.reverse)

partial def matchesRows : Value → List (List Nat) → Bool
  | .nil, [] => true
  | .cons row rest, x :: xs => matchesRow row x && matchesRows rest xs
  | _, _ => false
where
  matchesRow : Value → List Nat → Bool
    | .nil, [] => true
    | .cons (.nat y) tail, z :: zs => y == z && matchesRow tail zs
    | _, _ => false

def measureSort (depth seed edits : Nat) (dcg : Bool) : IO Nat := do
  let (program, expected) := trial depth seed edits dcg
  let start ← IO.monoNanosNow
  match (eval 1000000000 [] program).run ({mode := .timing} : State TreeGraph) with
  | .error msg => throw (IO.userError msg)
  | .ok (value, _) =>
    let elapsed := (← IO.monoNanosNow) - start
    unless matchesRows value expected do throw (IO.userError "incorrect sort")
    return elapsed

def main : IO Unit := do
  IO.println "size,seed,edits,fresh_ns,dcg_ns"
  for d in [5, 6, 7, 8] do
    for seed in [10:16] do
      let steps := [0, 1, 2, 4, 8, 16]
      for i in [:steps.length] do
        let edits := steps[(i + seed) % steps.length]!
        let first := i % 2 == 0
        let a ← measureSort d seed edits first
        let b ← measureSort d seed edits (!first)
        if seed > 10 then
          IO.println s!"{2^d},{seed},{edits},{if first then b else a},{if first then a else b}"
