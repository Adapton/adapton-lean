import AdaptonLean.Core.Engine

namespace Adapton.Tests
open Exp

private def putX (n : Nat) := put (nat 1) (nat n)
private def demand := force (pointer (nat 3))
private def initial :=
  lett "_" (putX 0) <|
  lett "_" (put (nat 2) (thunk (prim .mod (get (pointer (nat 1))) (nat 2)))) <|
  lett "_" (put (nat 3) (thunk (force (pointer (nat 2))))) demand

private def windows : List (Exp × Value × List Nat) :=
  [(initial, .nat 0, [3,1,2,2,0,0,0,0,0,0]),
   (putX 2, .ptr (.nat 1), [1,0,0,0,0,0,2,0,0,0]),
   (demand, .nat 0, [0,1,1,0,1,1,0,1,1,2]),
   (demand, .nat 0, [0,0,1,0,0,1,0,0,0,0]),
   (lett "_" (putX 3) demand, .nat 1, [1,1,2,0,2,1,2,0,0,2]),
   (lett "_" (putX 4) (lett "_" (putX 3) demand), .nat 1, [2,0,1,0,0,2,2,2,2,2])]

private def probe (mode : RunMode) : M ListGraph Bool := do
  let mut previous := [0,0,0]
  let mut index := 0
  for (term, answer, row) in windows do
    resetStats
    let result ← eval 200 [] term
    if index != 1 then Adapton.checkpoint (.nat 3)
    let s ← getThe (State ListGraph)
    let expected := if mode == .timing then List.replicate 10 0 else row
    if result != answer || s.direct.snapshot != expected then
      throw s!"{repr mode} expected {expected}, got {s.direct.snapshot}"
    if mode != .history && (!s.history.events.isEmpty || !s.history.nodes.isEmpty || !s.history.edges.isEmpty) then
      throw "performance retained history"
    if mode == .history && s.history.events.isEmpty then throw "missing history"
    if mode == .history && index != 1 then
      let ids := [Sym.nat 1, .nat 2, .nat 3]
      let versions := ids.map (versionOf s)
      let changes := List.zipWith (· != ·) previous versions
      let expectedChanges := match index with
        | 2 => [true,true,false]
        | 3 => [false,false,false]
        | 5 => [true,false,false]
        | _ => [true,true,true]
      let values := ids.map fun k => match Store.getNode s.g k with
        | Option.some (.cell v) => Option.some v
        | Option.some (.thunk t) => t.result.map Prod.snd
        | _ => Option.none
      let x := if index == 0 then 0 else if index < 4 then 2 else 3
      if changes != expectedChanges || values != [Option.some (.nat x), Option.some answer, Option.some answer] then
        throw "unexpected settled checkpoint"
      previous := versions
    index := index + 1
  return true

private def checkModes : Except String Bool := do
  for mode in [RunMode.timing, .performance, .history] do
    let (_, s) ← (probe mode).run {mode}
    if s.history.checkpoints.length != (if mode == .history then 5 else 0) then throw "bad checkpoint count"
  return true

#guard match checkModes with | .ok true => true | _ => false
-- An immediately forced put still has both obligations. Overwriting the
-- child with a constant that returns the same answer must restore its read.
private def paired (mode : RunMode) : M ListGraph Bool := do
  let child := put (nat 2) (thunk (prim .mod (get (pointer (nat 1))) (nat 2)))
  let body := force child
  let parent := put (nat 3) (thunk body)
  let _ ← eval 300 [] (putX 2)
  -- Prewarm the child to exercise completion of an already clean force.
  let _ ← eval 300 [] body
  let _ ← eval 300 [] parent
  for (op, want) in [(unit,0), (putX 4,0), (putX 5,1),
                     (put (nat 2) (thunk (nat 1)),1), (putX 6,0)] do
    let _ ← eval 300 [] op
    let answer ← eval 300 [] demand
    if answer != .nat want then throw "wrong memo result"
    let s ← getThe (State ListGraph)
    let Option.some (.thunk t) := Store.getNode s.g (.nat 3) | throw "missing parent"
    let actions : List Action := t.trace.filterMap fun i => (Store.getEdge s.g i).map (·.action)
    match mode, actions with
    | .history, [.put _, .force (Option.some v) .nil] =>
      if v != answer then throw "stale history observation"
    | .timing, [.putForce _ (Option.some v)]
    | .performance, [.putForce _ (Option.some v)] =>
      if v != answer || !s.history.events.isEmpty then throw "stale fast observation"
    | _, _ => throw "unexpected trace"
  return true

private def pairedModes : Except String Bool := do
  for mode in [RunMode.timing, .performance, .history] do
    let _ ← (paired mode).run {mode}
    -- A later different allocation in the same running parent is still
    -- double use even when the earlier put and force share one edge.
    let conflict := lett "_" (force (put (nat 2) (thunk (nat 1))))
      (put (nat 2) (thunk (nat 2)))
    let bad := force (put (nat 3) (thunk conflict))
    let start : State ListGraph := {mode}
    match (eval 300 [] bad).run start with
    | .error msg => if !msg.startsWith "double use" then throw msg
    | .ok _ => throw "double use accepted"
  return true

#guard match pairedModes with | .ok true => true | _ => false
end Adapton.Tests
