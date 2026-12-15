/-
Theorems about the evaluator, each checked by the kernel when `lake build` builds this file: `decide +kernel` runs the
program in the kernel itself, with the specification's storage (`ListGraph`), and with no compiled-code axiom. Read after
Core/Engine.lean; these are the smallest whole programs in the repository, and a good place to start running things
(`adapton-lean history test_events`).

- Fumola's own pinned histories (crates/fumola/tests/test_adapton_graphical.rs, and the poke tests adapton-rs's
  tests/history.rs and adapton-ml's test/test_adapton.ml check too): the same events, edge ids, node ids and meta-times;
- a recursive function inside thunks;
- projected gets and forces (adapton-ml's test/test_adapton.ml, "projections");
- timed spans, and the counts their ends carry.

The programs are written with the constructors of `Exp` directly, not Core/Notation.lean, to read as Fumola's tests.
-/
import AdaptonLean.Core.Engine

namespace Adapton.Tests
open Exp

/-! ## Fumola's pinned histories -/

/-- the node id of name `i`'s version made at meta-time `m` -/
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

/-! ## A recursive function inside thunks -/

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

/-! ## Projections (adapton-ml's test/test_adapton.ml, "projections: an edge that depends on part of a value") -/

private def txt (s : String) : Exp := sym (.text s)
private def path : List Exp → Exp
  | [] => nil
  | s :: rest => cons s (path rest)
/-- how many re-evaluations a run's history holds -/
def reevaluations (h : History) : Nat := (h.events.filter fun e => match e.2 with
  | .repairEnd _ .reevaluated => true
  | _ => false).length

/-- A thunk reads the first of a pair by a projected get: a change to the second signals nothing, and a change to the
first re-runs it. -/
def projGetProg : Exp :=
  lett "c" (put (txt "p") (pair (nat 1) (nat 2))) <|
  lett "t" (put (txt "px") (thunk (prim .mul (nat 10) (getAt (var "c") (path [nat 0]))))) <|
  lett "a" (force (var "t")) <|
  lett "_" (put (txt "p") (pair (nat 1) (nat 99))) <|
  lett "b" (force (var "t")) <|
  lett "_" (put (txt "p") (pair (nat 3) (nat 99))) <|
  pair (var "a") (pair (var "b") (force (var "t")))

theorem proj_get :
    ((run 400 projGetProg).toOption.map fun (v, s) =>
      (v == .pair (.nat 10) (.pair (.nat 10) (.nat 30)), reevaluations s.history)) = some (true, 1) := by
  decide +kernel

/-- A projected force: a repair stops where the part is unchanged (the pair re-runs, the first of it does not). -/
def projForceProg : Exp :=
  lett "c" (put (txt "c") (pair (nat 1) (nat 2))) <|
  lett "p" (put (txt "pair") (thunk (get (var "c")))) <|
  lett "f" (put (txt "fst") (thunk (forceAt (var "p") (path [nat 0])))) <|
  lett "a" (force (var "f")) <|
  lett "_" (put (txt "c") (pair (nat 1) (nat 5))) <|
  pair (var "a") (force (var "f"))

theorem proj_force :
    ((run 400 projForceProg).toOption.map fun (v, s) =>
      (v == .pair (.nat 1) (.nat 1), reevaluations s.history)) = some (true, 1) := by
  decide +kernel

/-- By key and several at once: changes beside the parts read re-run nothing; a key gone re-runs its lookup. -/
def projKeyPickProg : Exp :=
  let kv (k : String) (x : Nat) := pair (txt k) (nat x)
  lett "l" (put (txt "l") (cons (kv "a" 1) (cons (kv "b" 2) nil))) <|
  lett "tl" (put (txt "lookup") (thunk (getAt (var "l") (path [pair (nat 2) (txt "b")])))) <|
  lett "n" (put (txt "n") (pair (nat 1) (pair (pair (nat 2) (nat 3)) (nat 4)))) <|
  lett "tn" (put (txt "both") (thunk (getAt (var "n") (path [pair (nat 3) (cons (path [nat 0]) (cons (path [nat 1, nat 0, nat 0]) nil))])))) <|
  lett "a" (pair (force (var "tl")) (force (var "tn"))) <|
  lett "_" (put (txt "l") (cons (kv "a" 7) (cons (kv "b" 2) nil))) <|
  lett "_" (put (txt "n") (pair (nat 1) (pair (pair (nat 2) (nat 9)) (nat 8)))) <|
  lett "b" (pair (force (var "tl")) (force (var "tn"))) <|
  lett "_" (put (txt "l") (cons (kv "a" 7) nil)) <|
  tup3 (var "a") (var "b") (force (var "tl"))
where tup3 a b c := pair a (pair b c)

theorem proj_key_pick :
    ((run 600 projKeyPickProg).toOption.map fun (v, s) =>
      let first := Value.pair (.some (.nat 2)) (.cons (.nat 1) (.cons (.nat 2) .nil))
      (v == .pair first (.pair first .none), reevaluations s.history)) = some (true, 1) := by
  decide +kernel

/-- A projected edge records its projection; an edge without one records none. -/
theorem proj_history :
    ((run 400 projGetProg).toOption.map fun (_, s) =>
      (s.history.edges.any (fun e => match e.2.2.action with | .get _ (Option.some ".0") => true | _ => false),
       s.history.edges.all (fun e => match e.2.2.action with
         | .force _ _ p | .forceBegin _ p => p == Option.none
         | _ => true))) = some (true, true) := by
  decide +kernel

/-! ## Timed spans (adapton-ml's `Engine.timed`): no meta-time at either end, and the counts at the end -/

/-- `t := thunk { 44 }; timed "first" { force t }; timed "again" { force t }`: the first span's force misses and runs
the body, the second's reuses the result. Each `timeEnd` carries its span's counts (puts, gets, forces, misses,
re-evaluations, reuses), the graphical rules' instances within it (Core/Deriv.lean's `Counts`). -/
def testTimedProg : Exp :=
  lett "t" (put (nat 1) (thunk (nat 44))) <|
  lett "_" (timed "first" (force (var "t"))) <|
  timed "again" (force (var "t"))

theorem test_timed :
    eventsOf testTimedProg = some
      [ (1, .addNode (n 1 1)), (1, .addEdge 1001), (1, .timeBegin "first"), (2, .addEdge 1002),
        (2, .forceBegin 1002 none), (3, .forceEnd 1002), (3, .updateEdge 1002), (3, .timeEnd "first" [0, 0, 1, 1, 0, 0]),
        (3, .timeBegin "again"), (4, .forceBegin 1003 (some 3)), (4, .forceEnd 1003),
        (4, .timeEnd "again" [0, 0, 1, 0, 0, 1]) ] := by
  decide +kernel

end Adapton.Tests
