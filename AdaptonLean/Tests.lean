/-
Fumola's own pinned histories (crates/fumola/tests/test_adapton_graphical.rs, and the poke tests adapton-rs's
tests/history.rs and adapton-ml's test/test_adapton.ml check too), as theorems about the evaluator: the same events,
edge ids, node ids and meta-times.
-/
import AdaptonLean.Engine

namespace Adapton.Tests
open Exp

private def n (i m : Nat) : NodeId := ⟨some (.nat i), m⟩

/-- Fumola: `force (1 := thunk { force (2 := thunk { 44 }) })`. -/
def testEventsProg : Exp := force (put (nat 1) (thunk (force (put (nat 2) (thunk (nat 44))))))

theorem test_events :
    eventsOf testEventsProg = some
      [ (1, .addNode (n 1 1)), (1, .addEdge 1001), (2, .addEdge 1002), (2, .forceBegin 1002 none),
        (3, .addNode (n 2 3)), (3, .addEdge 1003), (4, .addEdge 1004), (4, .forceBegin 1004 none),
        (5, .forceEnd 1004), (5, .updateEdge 1004), (6, .forceEnd 1002), (6, .updateEdge 1002) ] := by
  decide +kernel

/-- Fumola: `A.poke(p, 1); A.poke(p, 1); A.poke(p, 2)` with `p = A.pointer(7)`: a poke of an equal value changes
nothing, and no poke makes an edge. -/
def testPokeEventsProg : Exp :=
  lett "_" (poke (nat 7) (nat 1)) (lett "_" (poke (nat 7) (nat 1)) (poke (nat 7) (nat 2)))

theorem test_poke_events :
    eventsOf testPokeEventsProg = some [ (1, .pokeNode (n 7 1)), (3, .pokeNode (n 7 3)) ] := by
  decide +kernel

/-- Fumola: `let p = 7 := 1; let t = 8 := thunk { @p }; force t; A.poke(p, 2)`: the poke signals the get and, upstream
of it, the top level's force. -/
def testPokeSignalsProg (andForce : Bool) : Exp :=
  lett "p" (put (nat 7) (nat 1)) <|
  lett "t" (put (nat 8) (thunk (get (var "p")))) <|
  lett "_" (force (var "t")) <|
  if andForce then lett "_" (poke (var "p") (nat 2)) (force (var "t")) else poke (var "p") (nat 2)

theorem test_poke_signals :
    eventsOf (testPokeSignalsProg false) = some
      [ (1, .addNode (n 7 1)), (1, .addEdge 1001), (2, .addNode (n 8 2)), (2, .addEdge 1002), (3, .addEdge 1003),
        (3, .forceBegin 1003 none), (4, .addEdge 1004), (5, .forceEnd 1003), (5, .updateEdge 1003),
        (6, .pokeNode (n 7 6)), (6, .signalingBegin (n 7 6)), (6, .edgeSignaled 1004), (6, .edgeSignaled 1003),
        (6, .signalingEnd (n 7 6)) ] := by
  decide +kernel

/-- And the force after it re-evaluates the thunk, its get having seen 1, and returns 2. -/
theorem test_poke_signals_repair :
    ((run 200 (testPokeSignalsProg true)).toOption.map fun (v, s) =>
      (v == .nat 2, s.history.events.any (·.2 == .repairEnd (n 8 2) .reevaluated))) = some (true, true) := by
  decide +kernel

end Adapton.Tests

namespace Adapton.Tests
open Exp

/-- A recursive function over a list, inside thunks: each element's double, summed, by a thunk per suffix named by
its length. -/
def sumDoublesProg : Exp :=
  lett "sum" (fix "sum" "l" (caseList (var "l") (nat 0) "h" "t"
      (prim .add (prim .add (var "h") (var "h"))
        (force (put (symCall (sym (.text "sum")) (app (fix "len" "l" (caseList (var "l") (nat 0) "_h" "r"
            (prim .add (nat 1) (app (var "len") (var "r"))))) (var "t")))
          (thunk (app (var "sum") (var "t")))))))) <|
  app (var "sum") (cons (nat 1) (cons (nat 2) (cons (nat 3) nil)))

theorem sum_doubles : ((run 400 sumDoublesProg).toOption.map (·.1 == .nat 12)) = some true := by decide +kernel

end Adapton.Tests
