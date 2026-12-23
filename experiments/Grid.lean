import AdaptonLean

/- Lower the shared straight-line chunk programs to the core calculus.
   The evaluator owns all memoization, trie cells, dependencies and repair. -/
open Adapton Adapton.Exp Adapton.Notation

def reg (i : String) := v ("r" ++ i)

def instruction : List String → Exp × List String
  | "N" :: x :: xs => (n x.toNat!, xs)
  | "P" :: a :: b :: xs => (pair (reg a) (reg b), xs)
  | "F" :: a :: xs => (fst (reg a), xs)
  | "S" :: a :: xs => (snd (reg a), xs)
  | "A" :: a :: b :: xs => (add (reg a) (reg b), xs)
  | "C" :: a :: b :: x :: y :: xs => (ite (eq (reg a) (reg b)) (reg x) (reg y), xs)
  | "R" :: name :: xs => (pointer (txt name), xs)
  | "G" :: a :: xs => (get (reg a), xs)
  | "W" :: name :: a :: xs => (put (txt name) (reg a), xs)
  | _ => panic! "invalid grid instruction"

partial def body (words : List String) (i : Nat) (dest : String) : Exp :=
  if words.isEmpty then reg dest else
    let (e, rest) := instruction words
    lett s!"r{i}" e (body rest (i+1) dest)

partial def numbers : Value → List Nat
  | .pair (.nat x) xs => x :: numbers xs
  | .nat 0 => []
  | _ => panic! "invalid result"

def main (args : List String) : IO UInt32 := do
  let [file,output] := args | return 2
  let mut state : Adapton.State TreeGraph := {}
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let words := line.splitOn " "
    let demand := words.head! == "D"
    let (env,program) : Env × Exp := if demand then
        ([], words.tail!.foldr (fun id rest => pair (force (pointer (txt ("chunk" ++ id)))) rest) (n 0))
      else
        let code := body (words.drop 2) 0 words[1]!
        -- All register references are local. A closed thunk captures the empty
        -- environment, so avoid scanning a large body for free variables.
        if words.head! == "I" then ([],code) else
          ([("closed", .thunk [] code)], put (txt ("chunk" ++ words.head!)) (v "closed"))
    match (eval 1000000000 env program).run state with
    | .error msg => IO.eprintln msg; return 1
    | .ok (value,s) =>
      state := s
      if demand then
        let mut row := #[]
        let mut rest := value
        for _ in words.tail! do
          let .pair part more := rest | return 3
          row := row ++ (numbers part).toArray
          rest := more
        IO.println ("OUT [" ++ ",".intercalate (row.toList.map toString) ++ "]")
  IO.FS.writeFile output state.history.json
  return 0
