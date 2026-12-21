/-
The history: every event, node version and edge, as the standard records them (Adapton/adapton-consensus), with
Fumola's identities, and the JSON Fumola's `IntoJSON` writes, as adapton-rs (src/history.rs) and adapton-ml
(src/history.ml) write it.

- A meta-time counts the engine's steps: one more at each put, poke, get, force, end of an evaluation and
  re-evaluation. Every item carries the meta-time it was made at.
- A node id is (space, time, meta-time): the node's full name (`none`: the top level, Fumola's `Here`), the time (always
  `Now`: no symbolic time here) and the meta-time of the version.
- An edge id counts from 1001.
- A timed span's two events, `timeBegin` and `timeEnd`, take no meta-time; the end carries the span's counts.

Values and thunk bodies are kept as text, as each implementation keeps them; the standard compares everything else.
So the types here are the engine's records (Graph.lean) as text: `HNode` is a `Node`, `HEdge` an `Edge`, `HAction` an
`Action`, the `H` for "history". The engine makes them (Engine.lean's `logNode` and `logEdge`); a derivation carries
them (Deriv.lean); `History.json` writes them.
-/
import AdaptonLean.Core.Syntax

namespace Adapton

/-! ## Identities, events, nodes and edges -/

/-- A node version's id: its name (`none`, the top level) and the meta-time it was made at. The time, always `Now`,
is left out. -/
structure NodeId where
  space : Option Sym
  metaTime : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- How a repair ended: every edge realigned, or the thunk re-evaluated. -/
inductive Outcome where
  | aligned | reevaluated
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The events, as the standard names them. -/
inductive Event where
  /-- a put made a node (a version) -/
  | addNode (n : NodeId)
  /-- a poke made a node: no allocation edge follows -/
  | pokeNode (n : NodeId)
  | addEdge (e : Nat)
  /-- a completed force updated its edge -/
  | updateEdge (e : Nat)
  /-- an edge left the live graph: a re-evaluated thunk's old trace -/
  | removeEdge (e : Nat)
  /-- by this edge; the cached result's meta-time when it found one -/
  | forceBegin (e : Nat) (hit : Option Nat)
  | forceEnd (e : Nat)
  | signalingBegin (n : NodeId)
  | signalingEnd (n : NodeId)
  | edgeSignaled (e : Nat)
  | repairBegin (n : NodeId)
  | repairEnd (n : NodeId) (o : Outcome)
  | edgeAligned (e : Nat)
  /-- a timed span begins (it takes no meta-time) -/
  | timeBegin (label : String)
  /-- the timed span ends, with what was counted within it: puts, gets, forces, misses, re-evaluations, reuses (the
  instances of the graphical rules within the span, Deriv.lean's `Counts`) -/
  | timeEnd (label : String) (counts : List Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A node as it stood, as text. -/
inductive HNode where
  | nonThunk (value : String)
  | thunk (body : String) (trace : List Nat) (space : Option Sym) (result : Option (Nat × String))
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What an edge records, as text. -/
inductive HAction where
  /-- a force under way: the thunk, as text, and its projection, if any -/
  | forceBegin (thunk : String) (proj : Option String)
  /-- a completed force: the thunk, the result seen, and the projection, if any -/
  | force (thunk value : String) (proj : Option String)
  /-- an allocation: what was put -/
  | put (value : String)
  /-- a read: the value seen, and the projection, if any -/
  | get (value : String) (proj : Option String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An edge as it stood, as text: `signaled` is the edge's status. -/
structure HEdge where
  source : NodeId
  target : NodeId
  action : HAction
  metaTimes : Nat × Nat
  signaled : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure SiteComparison where
  prior : Option NodeId
  current : Option NodeId
  kind : String
  relation : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Checkpoint where
  count : Nat
  previous : Option Nat
  root : NodeId
  comparisons : List SiteComparison
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Checkpoints are optional side data, outside the derivation. -/
structure History where
  /-- (meta-time, event), in order -/
  events : List (Nat × Event)
  /-- (meta-time, version, node as it stood), in order -/
  nodes : List (Nat × NodeId × HNode)
  /-- (meta-time, edge id, edge as it stood), in order -/
  edges : List (Nat × Nat × HEdge)
  checkpoints : List Checkpoint := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## JSON, as Fumola's IntoJSON writes it (and adapton-ml's `History.to_json`, character for character) -/

private def hex4 (n : Nat) : String :=
  let d := (Nat.toDigits 16 n)
  String.ofList (List.replicate (4 - d.length) '0' ++ d)

def jsonString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\r' then "\\r" else if c == '\t' then "\\t"
    else if c.toNat < 0x20 || c.toNat >= 0x7f then "\\u" ++ hex4 c.toNat
    else c.toString) ++ "\""

private def jarray (l : List String) : String := "[\n" ++ ",\n".intercalate l ++ "\n]"
private def spaceText : Option Sym → String
  | none => "Here"
  | some s => s.print
private def nodeIdJson (n : NodeId) : String :=
  "[" ++ jsonString (spaceText n.space) ++ "," ++ jsonString "Now" ++ "," ++ jsonString (toString n.metaTime) ++ "]"
private def edgeIdJson (e : Nat) : String := jsonString (toString e)

def Event.json : Nat × Event → String
  | (m, ev) =>
    let typed (t : String) := ", \"type\": " ++ jsonString t
    let ofNode t n := typed t ++ ", \"nodeId\": " ++ nodeIdJson n
    let ofEdge t x := typed t ++ ", \"edgeId\": " ++ edgeIdJson x
    let ofSpan t l := typed t ++ ", \"span\": " ++ jsonString l
    let body := match ev with
      | .addNode n => ofNode "addNode" n
      | .pokeNode n => ofNode "pokeNode" n
      | .addEdge x => ofEdge "addEdge" x
      | .updateEdge x => ofEdge "updateEdge" x
      | .removeEdge x => ofEdge "removeEdge" x
      | .forceBegin x hit => ofEdge "forceBegin" x ++
          (match hit with | none => ", \"cacheMiss\": true" | some m => ", \"cacheHit\": " ++ toString m)
      | .forceEnd x => ofEdge "forceEnd" x
      | .signalingBegin n => ofNode "signalingBegin" n
      | .signalingEnd n => ofNode "signalingEnd" n
      | .edgeSignaled x => ofEdge "edgeSignaled" x
      | .repairBegin n => ofNode "repairBegin" n
      | .repairEnd n o => ofNode "repairEnd" n ++ ", \"outcome\": " ++
          (match o with | .aligned => "\"aligned\"" | .reevaluated => "\"reevaluated\"")
      | .edgeAligned x => ofEdge "edgeAligned" x
      | .timeBegin l => ofSpan "timeBegin" l
      | .timeEnd l c => ofSpan "timeEnd" l ++ ", \"counts\": [" ++ ",".intercalate (c.map toString) ++ "]"
    "{ \"metaTime\":" ++ toString m ++ body ++ "}"

def HNode.json : HNode → String
  | .nonThunk v => "{ \"type\": \"nonThunk\" , \"value\": " ++ jsonString v ++ "}"
  | .thunk body trace s result =>
    "{ \"type\": \"thunk\" , \"body\": " ++ jsonString body ++ ", \"trace\": " ++ jarray (trace.map edgeIdJson) ++
    ", \"space\": " ++ jsonString (spaceText s) ++ ", \"result\": " ++
    (match result with | none => "null" | some (m, v) => "[" ++ jsonString (toString m) ++ ", " ++ jsonString v ++ "]") ++ "}"

/-- A projected edge's projection (none: nothing written, so a history without projections is as before). -/
private def projJson : Option String → String
  | none => ""
  | some p => ", \"projection\": " ++ jsonString p

def HAction.json : HAction → String
  | .force t v p => "{ \"type\": \"force\" , \"thunk\": " ++ jsonString t ++ ", \"value\": " ++ jsonString v ++ projJson p ++ "}"
  | .forceBegin t p => "{ \"type\": \"forceBegin\" , \"thunk\": " ++ jsonString t ++ projJson p ++ "}"
  | .put v => "{ \"type\": \"put\" , \"value\": " ++ jsonString v ++ "}"
  | .get v p => "{ \"type\": \"get\" , \"value\": " ++ jsonString v ++ projJson p ++ "}"

/-- An edge, with the status (which Fumola's `fromEdge` leaves out) last. -/
def HEdge.json (e : HEdge) : String :=
  let (a, z) := e.metaTimes
  "{ \"source\":" ++ nodeIdJson e.source ++ ", \"target\": " ++ nodeIdJson e.target ++ ", \"action\": " ++
  e.action.json ++ ", \"metaTimes\": " ++ (if a == z then toString a else "[" ++ toString a ++ ", " ++ toString z ++ "]") ++
  ", \"status\": " ++ (if e.signaled then "\"signaled\"" else "\"aligned\"") ++ "}"

private def comparisonJson (c : SiteComparison) : String :=
  "{\"before\":" ++ ((c.prior.map nodeIdJson).getD "null") ++
  ",\"after\":" ++ ((c.current.map nodeIdJson).getD "null") ++
  ",\"kind\":" ++ jsonString c.kind ++ ",\"relation\":" ++ jsonString c.relation ++ "}"

private def checkpointJson (c : Checkpoint) : String :=
  "{\"eventCount\":" ++ toString c.count ++ ",\"previousEventCount\":" ++
  ((c.previous.map toString).getD "null") ++ ",\"root\":" ++ nodeIdJson c.root ++
  ",\"comparisons\":" ++ jarray (c.comparisons.map comparisonJson) ++ "}"

/-- The whole history: `{ "events": [...], "nodes": [...], "edges": [...] }`. -/
def History.json (h : History) : String :=
  "{ \"events\": \n" ++ jarray (h.events.map Event.json) ++ "\n,\n\"nodes\": \n" ++
  jarray (h.nodes.map fun (m, id, n) =>
    "{ \"metaTime\":" ++ toString m ++ ", \"nodeId\": " ++ nodeIdJson id ++ ", \"node\": " ++ n.json ++ "}") ++
  "\n,\n\"edges\": \n" ++
  jarray (h.edges.map fun (m, id, e) =>
    "{ \"metaTime\":" ++ toString m ++ ", \"edgeId\": " ++ edgeIdJson id ++ ", \"edge\": " ++ e.json ++ "}") ++
  (if h.checkpoints.isEmpty then "" else ",\"checkpoints\":" ++ jarray (h.checkpoints.map checkpointJson)) ++
  "\n\n}"

end Adapton
