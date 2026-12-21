import AdaptonLean

/- Lower the bounded plans to closed expressions in the Core calculus. -/
open Adapton Adapton.Exp Adapton.Notation

private def demand (x : String) := force (pointer (txt x))
private def readCell (x : String) := get (pointer (txt x))
private def singleton (a : String) := cons (n a.toNat!) nil

private def join (a b : String) :=
  ap (rfn "append" ["x","y"]
    (caseList (v "x") (v "y") "h" "t" (cons (v "h") (ap (v "append") [v "t", v "y"]))))
    [demand a, demand b]

private def compute : List String → Exp
  | ["leaf", x] => readCell x
  | ["merge", a, b] =>
    ap (rfn "merge" ["x","y"]
      (caseList (v "x") (v "y") "h" "t"
        (caseList (v "y") (v "x") "k" "u"
          (ite (le (v "h") (v "k"))
            (cons (v "h") (ap (v "merge") [v "t",v "y"]))
            (cons (v "k") (ap (v "merge") [v "x",v "u"]))))))
      [demand a, demand b]
  | ["range", x, lo, hi] =>
    ap (rfn "select" ["xs"]
      (caseList (v "xs") nil "h" "t"
        (lett "rest" (ap (v "select") [v "t"])
          (ite (and_ (le (n lo.toNat!) (v "h")) (lt (v "h") (n hi.toNat!)))
            (cons (v "h") (v "rest")) (v "rest"))))) [demand x]
  | ["join", a, b] => join a b
  | ["end", a] => singleton a
  | ["gate", x, a, b] => ite (eq (hd (readCell "present")) (n 1)) (join a b) (singleton x)
  | ["publish", x] => lett "xs" (demand x) (lett "_" (put (txt "published") (v "xs")) (v "xs"))
  | ["first"] => cons (hd (readCell "published")) nil
  | ["wrap", x] => demand x
  | ["observe", x, y] => lett "xs" (demand x) (lett "_" (demand y) (v "xs"))
  | _ => panic! "bad task"

private def command : List String → Exp
  | "cell" :: x :: xs => put (txt x) (xs.foldr (fun i t => cons (n i.toNat!) t) nil)
  | "task" :: x :: op => put (txt x) (thunk (compute op))
  | ["demand", x] => demand x
  | _ => panic! "bad command"

private partial def numbers : Value → List Nat
  | .cons (.nat x) xs => x :: numbers xs
  | .nil => []
  | _ => panic! "invalid result"

def main (args : List String) : IO UInt32 := do
  let [file,output,enabled] := args | return 2
  let mut state : Adapton.State TreeGraph := {}
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let words := line.splitOn " "
    match (eval 100000 [] (command words)).run state with
    | .error msg => IO.eprintln msg; return 1
    | .ok (value,s) =>
      state := s
      if words.head! == "demand" then
        if enabled == "on" then
          match (Adapton.checkpoint (.text words[1]!)).run s with
          | .error msg => IO.eprintln msg; return 1
          | .ok (_,next) => state := next
        IO.println s!"OUT {numbers value}"
        IO.println s!"COUNTS {state.direct.snapshot}"
  IO.FS.writeFile output state.history.json
  return 0
