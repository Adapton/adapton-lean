/-
The demanded computation graph (DCG): what its nodes and edges hold while a program runs, and the storage that keeps
them. Read after Syntax.lean and before Engine.lean, which changes the graph step by step.

- A node, under its name (a `Sym`), is a cell holding a value, or a thunk holding its body, its cached result and its
  trace (the edges its last evaluation made, in order).
- An edge, under its id (a natural, from 1001), goes from the thunk whose evaluation made it (or the top level) to the
  node it acts on, and records what it saw there: a get, a force, an allocation (a put), or an immediate put and force. It is `signaled` when a
  change upstream may have made what it saw stale.

These are the engine's own records, with values as values. History mode keeps puts and forces separate and records the nodes and edges as text, in the
types History.lean defines (`HNode`, `HEdge`, `HAction`).
-/
import AdaptonLean.Core.Syntax
import Std.Data.TreeMap

namespace Adapton

/-! ## Nodes and edges -/

/-- An environment: variables and their values, innermost first. -/
abbrev Env := List (String × Value)

/-- What an allocation edge records: what was put. -/
inductive Alloc where
  | cell (v : Value)
  | thunk (env : Env) (body : Exp) (space : Option Sym)
  deriving Repr, BEq

/-- What an edge records about its target. -/
inductive Action where
  /-- a cell read, with the value seen, projected by `proj` (`[]`: all of it) -/
  | get (seen : Value) (proj : Value)
  /-- a thunk forced, with the result seen, projected (`none` while the force is under way) -/
  | force (seen : Option Value) (proj : Value)
  /-- an allocation: a put under this name, with what it put -/
  | put (a : Alloc)
  /-- Internal record for an immediately forced allocation. History uses the two original actions. -/
  | putForce (a : Alloc) (seen : Option Value)
  deriving Repr, BEq

/-- An edge, from a thunk's version (or the top level) to a node. -/
structure Edge where
  /-- the thunk whose trace this edge is in; `none` for the top level -/
  source : Option Sym
  /-- the meta-time of that thunk's version (0 for the top level) -/
  sourceMeta : Nat
  target : Sym
  /-- the meta-time of the access; for an allocation, of the version it made -/
  targetMeta : Nat
  action : Action
  /-- when it began and ended: equal, but for a completed force -/
  metaTimes : Nat × Nat
  /-- marked by a change upstream; cleared when a repair finds what it saw still holds -/
  signaled : Bool
  deriving Repr, BEq

/-- A thunk node: what was put (the captured bindings, the body, and the space it was put in), its cached result, and its
trace. -/
structure ThunkNode where
  env : Env
  body : Exp
  space : Option Sym
  /-- the cached result, with the meta-time it was made at -/
  result : Option (Nat × Value)
  /-- the edges its last evaluation made, by id, in order -/
  trace : List Nat
  deriving Repr, BEq

/-- A node: a cell or a thunk. -/
inductive Node where
  | cell (v : Value)
  | thunk (t : ThunkNode)
  deriving Repr, BEq

/-! ## The graph's storage

The engine is written once against `Store`: the nodes by name, the edges by id (with the live edges into each node, in
id order), and each name's newest version. Two instances: `ListGraph`, association lists, the specification, which the
kernel can evaluate (the theorems use it); and `TreeGraph`, balanced trees, for runs of real size. -/

/-- An association list's value under `k`, the first. -/
def alookup [BEq α] (l : List (α × β)) (k : α) : Option β := (l.find? (·.1 == k)).map (·.2)

/-- An association list with `k`'s value set: in place if `k` is there, else at the end. -/
def aset [BEq α] (l : List (α × β)) (k : α) (v : β) : List (α × β) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, v) else p else l ++ [(k, v)]

class Store (σ : Type) where
  empty : σ
  getNode : σ → Sym → Option Node
  setNode : σ → Sym → Node → σ
  getEdge : σ → Nat → Option Edge
  /-- a new edge, or a new state of one (its target unchanged) -/
  setEdge : σ → Nat → Edge → σ
  eraseEdge : σ → Nat → σ
  /-- the live edges into a node, in id order -/
  readers : σ → Sym → List Nat
  edgeCount : σ → Nat
  getVersion : σ → Sym → Option Nat
  setVersion : σ → Sym → Nat → σ

/-- The specification's storage: association lists (edges in id order, as ids only grow). -/
structure ListGraph where
  nodes : List (Sym × Node) := []
  edges : List (Nat × Edge) := []
  versions : List (Sym × Nat) := []

instance : Store ListGraph where
  empty := {}
  getNode g n := alookup g.nodes n
  setNode g n x := { g with nodes := aset g.nodes n x }
  getEdge g i := alookup g.edges i
  setEdge g i e := { g with edges := aset g.edges i e }
  eraseEdge g i := { g with edges := g.edges.filter (·.1 != i) }
  readers g t := (g.edges.filter fun p => p.2.target == t).map (·.1)
  edgeCount g := g.edges.length
  getVersion g n := alookup g.versions n
  setVersion g n v := { g with versions := aset g.versions n v }

/-- Storage for real runs: balanced trees, and an index of each node's readers. -/
structure TreeGraph where
  nodes : Std.TreeMap Sym Node compare := {}
  edges : Std.TreeMap Nat Edge compare := {}
  readersIx : Std.TreeMap Sym (Std.TreeMap Nat Unit compare) compare := {}
  versions : Std.TreeMap Sym Nat compare := {}

instance : Store TreeGraph where
  empty := {}
  getNode g n := g.nodes.get? n
  setNode g n x := { g with nodes := g.nodes.insert n x }
  getEdge g i := g.edges.get? i
  setEdge g i e :=
    let rs : Std.TreeMap Nat Unit compare := (g.readersIx.get? e.target).getD {}
    { g with edges := g.edges.insert i e, readersIx := g.readersIx.insert e.target (rs.insert i ()) }
  eraseEdge g i := match g.edges.get? i with
    | some e => { g with edges := g.edges.erase i, readersIx := g.readersIx.modify e.target (·.erase i) }
    | none => g
  readers g t := ((g.readersIx.get? t).map (·.keys)).getD []
  edgeCount g := g.edges.size
  getVersion g n := g.versions.get? n
  setVersion g n v := { g with versions := g.versions.insert n v }

end Adapton
