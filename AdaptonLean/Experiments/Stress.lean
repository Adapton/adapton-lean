/-
A feasibility probe: a program of about the standard's size, to time the evaluator and measure its derivation.

N cells `c(i)` and a chain of thunks `t(i)`, each the sum of its cell and the next thunk; then `edits` pokes, each
followed by a force of the chain's head, which repairs it.
-/
import AdaptonLean.Core.Engine

namespace Adapton.Stress
open Exp

def c (i : Exp) : Exp := symCall (sym (.text "c")) i
def t (i : Exp) : Exp := symCall (sym (.text "t")) i

def prog (n edits : Nat) : Exp :=
  lett "n" (nat n) <|
  lett "mk" (fix "mk" "i" (ite (prim .lt (var "i") (var "n"))
      (lett "_" (put (c (var "i")) (var "i")) (app (var "mk") (prim .add (var "i") (nat 1)))) unit)) <|
  lett "_" (app (var "mk") (nat 0)) <|
  lett "f" (fix "f" "i" (ite (prim .lt (var "i") (var "n"))
      (prim .add (get (c (var "i")))
        (force (put (t (prim .add (var "i") (nat 1))) (thunk (app (var "f") (prim .add (var "i") (nat 1)))))))
      (nat 0))) <|
  lett "top" (put (t (nat 0)) (thunk (app (var "f") (nat 0)))) <|
  lett "_" (force (var "top")) <|
  lett "edit" (fix "edit" "k" (ite (prim .lt (var "k") (nat edits))
      (lett "_" (poke (c (prim .add (var "k") (nat 7))) (prim .add (var "k") (nat 100000)))
        (lett "_" (force (var "top")) (app (var "edit") (prim .add (var "k") (nat 1)))))
      unit)) <|
  app (var "edit") (nat 0)

mutual
def derivSize : Deriv → Nat
  | .node _ body => 1 + itemsSize body
def itemsSize : List Item → Nat
  | [] => 0
  | .log _ :: rest => 1 + itemsSize rest
  | .sub d :: rest => derivSize d + itemsSize rest
end

end Adapton.Stress
