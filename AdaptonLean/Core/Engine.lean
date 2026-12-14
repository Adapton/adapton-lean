/-
The graphical semantics, runnable: the demanded computation graph (DCG) a program builds as it runs, its change
propagation (signal, then repair), and the history it logs.

This is the engine Adapton/adapton-consensus's standard was made from, as Fumola's graphical engine in history mode
does it and adapton-rs and adapton-ml do it too (their `put_node`, `signal`, `force_named`, `repair` and `evaluate`
are these functions, step for step). Written to be read as a specification: association lists rather than efficient
maps, the whole state in one structure, every step a state change in `M`.

The evaluator takes fuel: every recursive call spends one, so each function is total (structurally recursive on the
fuel) and running out is an error, never a wrong answer.
-/
import AdaptonLean.Core.Syntax
import AdaptonLean.Core.History
import AdaptonLean.Core.Deriv
import AdaptonLean.Core.Symbol
import Std.Data.TreeMap

namespace Adapton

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
  deriving Repr, BEq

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

structure ThunkNode where
  env : Env
  body : Exp
  space : Option Sym
  /-- the cached result, with the meta-time it was made at -/
  result : Option (Nat × Value)
  trace : List Nat
  deriving Repr, BEq

inductive Node where
  | cell (v : Value)
  | thunk (t : ThunkNode)
  deriving Repr, BEq

structure Frame where
  node : Sym
  /-- the meta-time of the version being evaluated -/
  version : Nat
  /-- the meta-time the evaluation began at -/
  metaBegin : Nat
  /-- newest first -/
  ftrace : List Nat
  savedSpace : Option Sym
  deriving Repr

/-! ## The graph's storage

The engine is written once against `Store`: the nodes by name, the edges by id (with the live edges into each node, in
id order), and each name's newest version. Two instances: `ListGraph`, association lists, the specification, which the
kernel can evaluate (the theorems use it); and `TreeGraph`, balanced trees, for runs of real size. -/

def alookup [BEq α] (l : List (α × β)) (k : α) : Option β := (l.find? (·.1 == k)).map (·.2)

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
    | some e =>
      let ix := match g.readersIx.get? e.target with
        | some rs => g.readersIx.insert e.target (rs.erase i)
        | none => g.readersIx
      { g with edges := g.edges.erase i, readersIx := ix }
    | none => g
  readers g t := ((g.readersIx.get? t).map (·.keys)).getD []
  edgeCount g := g.edges.size
  getVersion g n := g.versions.get? n
  setVersion g n v := { g with versions := g.versions.insert n v }

open Store

structure State (σ : Type) [Store σ] where
  g : σ := Store.empty
  nextEdge : Nat := 1001
  stack : List Frame := []
  space : Option Sym := none
  metaTime : Nat := 0
  /-- The derivation in progress: the rule instances open now, innermost first, each with its body so far (newest
  item first). The whole run's (`Rule.top`) is last. The state keeps no other log. -/
  open_ : List (Rule × List Item) := [(.top, [])]

/-- Close `d` into the open rule instances around it, innermost first. -/
def closeInto (d : Deriv) : List (Rule × List Item) → Deriv
  | [] => d
  | (r, items) :: rest => closeInto (.node r (.sub d :: items).reverse) rest

/-- Close the open rule instances: the derivation so far. -/
def closeAll : List (Rule × List Item) → Deriv
  | [] => .node .top []
  | (r, items) :: rest => closeInto (.node r items.reverse) rest

variable {σ : Type} [Store σ]

def State.deriv (s : State σ) : Deriv := closeAll s.open_

/-- The history: the derivation's. -/
def State.history (s : State σ) : History := s.deriv.history

abbrev M (σ : Type) [Store σ] := StateT (State σ) (Except String)

/-! ## The history -/

/-- An entry in the body of the innermost open rule instance. -/
def logEntry (e : Entry) : M σ Unit := modify fun s =>
  match s.open_ with
  | (r, items) :: rest => { s with open_ := (r, .log e :: items) :: rest }
  | [] => s

/-- Run `act` as the derivation of a premise: a rule instance of its own, its body what `act` logs. -/
def withRule (r : Rule) (act : M σ α) : M σ α := do
  modify fun s => { s with open_ := (r, []) :: s.open_ }
  let a ← act
  modify fun s => match s.open_ with
    | (r', items) :: (pr, pitems) :: rest => { s with open_ := (pr, .sub (.node r' items.reverse) :: pitems) :: rest }
    | _ => s
  pure a

/-- The innermost open rule, decided once its step has run. -/
def setRule (r : Rule) : M σ Unit := modify fun s =>
  match s.open_ with
  | (_, items) :: rest => { s with open_ := (r, items) :: rest }
  | [] => s

def ev (e : Event) : M σ Unit := do logEntry (.event (← get).metaTime e)
def tick : M σ Unit := modify fun s => { s with metaTime := s.metaTime + 1 }
def versionOf (s : State σ) (n : Sym) : Nat := (getVersion s.g n).getD 0
def nodeId (s : State σ) (n : Sym) : NodeId := ⟨some n, versionOf s n⟩

def showBody (env : Env) (body : Exp) : String := (Value.thunk env body).show
def bodyOf (s : State σ) (n : Sym) : String :=
  match getNode s.g n with
  | some (.thunk t) => showBody t.env t.body
  | _ => ""

def edgeRecord (s : State σ) (x : Edge) : HEdge :=
  let projText (p : Value) : Option String := match p with | .nil => none | p => some p.projText
  let action : HAction := match x.action with
    | .get v p => .get v.show (projText p)
    | .force none p => .forceBegin (bodyOf s x.target) (projText p)
    | .force (some v) p => .force (bodyOf s x.target) v.show (projText p)
    | .put (Alloc.cell v) => .put v.show
    | .put (Alloc.thunk env body _) => .put (showBody env body)
  ⟨⟨x.source, x.sourceMeta⟩, ⟨some x.target, x.targetMeta⟩, action, x.metaTimes, x.signaled⟩

def logEdge (id : Nat) : M σ Unit := do
  let s ← get
  match getEdge s.g id with
  | some x => logEntry (.edge s.metaTime id (edgeRecord s x))
  | none => pure ()

def logNode (n : Sym) (ver : Nat) : M σ Unit := do
  let s ← get
  let node : Option HNode := match (getNode s.g n : Option Node) with
    | some (.cell v) => some (.nonThunk v.show)
    | some (.thunk t) => some (.thunk (showBody t.env t.body) t.trace t.space (t.result.map fun (m, r) => (m, r.show)))
    | none => none
  match node with
  | some h => logEntry (.node s.metaTime ⟨some n, ver⟩ h)
  | none => pure ()

/-! ## The graph -/

def resolve (s : State σ) (n : Sym) : Sym := match s.space with | none => n | some sp => .call sp n

/-- Every live edge that reads `t`, in id order. -/
def readers (s : State σ) (t : Sym) : List Nat := Store.readers s.g t

/-- An edge out of the live graph: a RemoveEdge event. -/
def removeEdge (id : Nat) : M σ Unit := do
  let s ← get
  if (getEdge s.g id).isSome then
    set { s with g := eraseEdge s.g id }
    ev (.removeEdge id)

/-- A new edge from the running thunk (or the top level) to `target`, logged as made. -/
def newEdge (target : Sym) (targetMeta : Nat) (action : Action) : M σ Nat := do
  let s ← get
  let id := s.nextEdge
  let (source, sourceMeta) := match s.stack with | f :: _ => (some f.node, f.version) | [] => (none, 0)
  let stack := match s.stack with | f :: rest => { f with ftrace := id :: f.ftrace } :: rest | [] => []
  let edge : Edge := ⟨source, sourceMeta, target, targetMeta, action, (s.metaTime, s.metaTime), false⟩
  set { s with stack, nextEdge := id + 1, g := setEdge s.g id edge }
  logEdge id
  pure id

def allocOf : Node → Alloc
  | .cell v => .cell v
  | .thunk t => .thunk t.env t.body t.space

def allocSame : Alloc → Node → Bool
  | .cell x, .cell y => x == y
  | .thunk env body sp, .thunk t => sp == t.space && env == t.env && body == t.body
  | _, _ => false

def sameNode : Node → Node → Bool
  | .cell a, .cell b => a == b
  | .thunk a, .thunk b => a.space == b.space && a.env == b.env && a.body == b.body
  | _, _ => false

def edgeSignaled (s : State σ) (id : Nat) : Bool := match getEdge s.g id with | some x => x.signaled | none => false
def anySignaled (s : State σ) (trace : List Nat) : Bool := trace.any (edgeSignaled s)

/-- Whether the thunk under `n` has a signaled edge in its trace. -/
def thunkDirty (s : State σ) (n : Sym) : Bool :=
  match getNode s.g n with
  | some (.thunk t) => anySignaled s t.trace
  | _ => false

/-- An edge's status set, with an EdgeSignaled or EdgeAligned event and the edge as it now stands. -/
def setSignaled (id : Nat) (b : Bool) : M σ Unit := do
  let s ← get
  match getEdge s.g id with
  | some x =>
    set { s with g := setEdge s.g id { x with signaled := b } }
    ev (if b then .edgeSignaled id else .edgeAligned id)
    logEdge id
  | none => pure ()

/-! ## Signaling

From the node a put changed, mark each reader edge that is not already marked and whose recorded action is misaligned
with the new contents, then go on through each marked edge's source. A get is misaligned only when the value it saw
differs from the new one (a projected get: the projection re-applied to the new one, and no part counts as changed); a
force always is; an allocation by a thunk when what it allocated is not what the name holds
now. Past the first hop only forces are followed. The work list is a stack. -/

def signalReaders (forcesOnly : Bool) (fresh : Option Value) (now : Option Node) :
    List Nat → List (Sym × Bool) → M σ (List (Sym × Bool))
  | [], work => pure work
  | id :: ids, work => do
    let s ← get
    match getEdge s.g id with
    | some edge =>
      let misaligned := !edge.signaled && match edge.action with
        | .get seen p => !forcesOnly && (match fresh.bind (Value.part p) with | none => true | some n => !(seen == n))
        | .force _ _ => true
        | .put a => !forcesOnly && edge.source.isSome && (match now with | some n => !allocSame a n | none => false)
      if misaligned then
        setSignaled id true
        let work := match edge.source with | some src => (src, true) :: work | none => work
        signalReaders forcesOnly fresh now ids work
      else signalReaders forcesOnly fresh now ids work
    | none => signalReaders forcesOnly fresh now ids work

def signalLoop (fresh : Option Value) (now : Option Node) : Nat → List (Sym × Bool) → M σ Unit
  | _, [] => pure ()
  | 0, _ => throw "signal: out of fuel"
  | n + 1, (t, forcesOnly) :: rest => do
    let work ← signalReaders forcesOnly fresh now (readers (← get) t) rest
    signalLoop fresh now n work

/-- Nothing unless the node has a reader that could be marked (a get, a force, or a thunk's allocation). -/
def signal (target : Sym) (fresh : Option Value) (from_ : NodeId) : M σ Unit := do
  let s ← get
  let observed := (readers s target).any fun id =>
    match getEdge s.g id with
    | some { action := .put _, source, .. } => source.isSome
    | some _ => true
    | none => false
  if observed then withRule (.signal target) do
    ev (.signalingBegin from_)
    -- each pop past the first follows an edge this walk marked, so the edges' count bounds the pops
    signalLoop fresh (getNode s.g target) (edgeCount s.g + 2) [(target, false)]
    ev (.signalingEnd from_)

/-- Nominal Adapton's double use of one name, asked at the put: a thunk whose body is still running (that version of
it) holds an allocation edge to this name recording something else. -/
def checkDoubleUse (id : Sym) (node : Node) : M σ Unit := do
  let s ← get
  if s.stack.isEmpty then return
  for eid in readers s id do
    match getEdge s.g eid with
    | some { action := .put a, source := some src, sourceMeta, .. } =>
      if !allocSame a node && s.stack.any (fun f => f.node == src && f.version == sourceMeta) then
        throw s!"double use of `{id.print}`: `{src.print}`, still running, allocated something else under it (edge {eid})"
    | _ => pure ()

/-- Put `node` under `id`: the meta-time ticks; if the same is there already (a matched put), only an allocation edge;
else a new version, its AddNode event and allocation edge, and its readers signaled. A poke is the same with no
allocation edge, and a PokeNode event for its version. -/
def putNode (poke : Bool) (id : Sym) (node : Node) : M σ Unit := do
  let s ← get
  let (existed, same) := match getNode s.g id with
    | none => (false, false)
    | some old => (true, sameNode old node)
  let rule : Rule := match poke, same with
    | false, false => .putNew id
    | false, true => .putMatch id
    | true, false => .pokeNew id
    | true, true => .pokeMatch id
  withRule rule do
    tick
    if existed && !same then checkDoubleUse id node
    if same then
      if !poke then
        let eid ← newEdge id (versionOf s id) (.put (allocOf node))
        ev (.addEdge eid)
    else
      modify fun s => { s with g := setVersion (setNode s.g id node) id s.metaTime }
      let m := (← get).metaTime
      logNode id m
      let nid : NodeId := ⟨some id, m⟩
      if poke then ev (.pokeNode nid)
      else
        ev (.addNode nid)
        let eid ← newEdge id m (.put (allocOf node))
        ev (.addEdge eid)
      if existed then signal id (match node with | .cell v => some v | .thunk _ => none) nid

/-! ## The evaluator -/

def toSym : Value → M σ Sym
  | .sym s => pure s
  | .nat n => pure (.nat n)
  | v => throw s!"not a name: {v.show}"

/-- A pointer, or a name taken as one (Fumola's `A.pointer`). -/
def toPtr : Value → M σ Sym
  | .ptr p => pure p
  | .sym s => pure s
  | .nat n => pure (.nat n)
  | v => throw s!"not a pointer: {v.show}"

def primOp : Prim → Value → Value → M σ Value
  | .add, .nat a, .nat b => pure (.nat (a + b))
  | .sub, .nat a, .nat b => pure (.nat (a - b))
  | .lt, .nat a, .nat b => pure (.bool (a < b))
  | .le, .nat a, .nat b => pure (.bool (a ≤ b))
  | .eq, a, b => pure (.bool (a == b))
  | .mul, .nat a, .nat b => pure (.nat (a * b))
  | .div, .nat a, .nat b => pure (.nat (a / b))
  | .mod, .nat a, .nat b => pure (.nat (a % b))
  | .symLt, a, b => do pure (.bool ((← toSym a).mlCompare (← toSym b) == .lt))
  | .textCat, a, b => do pure (.sym (.text ((← toSym a).print ++ (← toSym b).print)))
  | .hashBit, a, .nat i => do pure (.nat ((sipHash13 (← toSym a).print >>> i.toUInt64) &&& 1).toNat)
  | op, a, b => throw s!"{repr op} of {a.show} and {b.show}"

/-- What a thunk made in `env` captures: the bindings its body names. -/
def capture (env : Env) (body : Exp) : Env := body.mentions.filterMap fun x => (alookup env x).map (x, ·)

/-- An expression's rule (an `if`'s is `ifTrue` until its condition says otherwise). -/
def expRule : Exp → ExpRule
  | .var _ => .var | .nat _ => .nat | .bool _ => .bool | .unit => .unit | .sym _ => .sym | .symCall _ _ => .symCall
  | .lett _ _ _ => .lett | .ite _ _ _ => .ifTrue | .prim _ _ _ => .prim | .put _ _ => .put | .get _ => .get
  | .force _ => .force | .thunk _ => .thunk | .poke _ _ => .poke | .within _ _ => .within | .lam _ _ => .lam
  | .app _ _ => .app | .fix _ _ _ => .fix | .pair _ _ => .pair | .fst _ => .fst | .snd _ => .snd | .nil => .nil
  | .cons _ _ => .cons | .caseList _ _ _ _ _ => .caseNil | .none => .none | .some _ => .some
  | .caseOpt _ _ _ _ => .caseNone | .symTag _ _ => .symTag | .symLevel _ => .symLevel | .peek _ _ => .peek | .symOf _ => .symOf
  | .getAt _ _ => .getAt | .forceAt _ _ => .forceAt | .pointer _ => .pointer

def thunkNode (id : Sym) : M σ ThunkNode := do
  match getNode (← get).g id with
  | some (.thunk t) => pure t
  | some (.cell _) => throw s!"force of `{id.print}`, a cell; get it"
  | none => throw s!"force of `{id.print}`, which no thunk is named"

/-- `E[get id]` for the projection `proj` (`[]`: all of it): the meta-time ticks, and the edge records the projection
and the part it saw, so that signaling and repair compare that part alone (adapton-ml's `get_at`). -/
def getPart (id : Sym) (proj : Value) : M σ Value := do
  tick
  let s ← get
  match getNode s.g id with
  | some (.cell v) =>
    match Value.part proj v with
    | some part =>
      let eid ← newEdge id s.metaTime (.get part proj)
      ev (.addEdge eid)
      pure part
    | none => throw s!"get of `{id.print}`: no part {proj.projText}"
  | some (.thunk _) => throw s!"get of `{id.print}`, a thunk; force it"
  | none => throw s!"get of `{id.print}`, which no cell is named"

mutual
def eval : Nat → Env → Exp → M σ Value
  | 0, _, _ => throw "out of fuel"
  | f + 1, env, e =>
    withRule (.exp (expRule e)) <|
    match e with
    | .var x => match alookup env x with
      | some v => pure v
      | none => throw s!"unbound variable {x}"
    | .nat n => pure (.nat n)
    | .bool b => pure (.bool b)
    | .unit => pure .unit
    | .sym s => pure (.sym s)
    | .symCall a b => do
      let sa ← toSym (← eval f env a)
      let sb ← toSym (← eval f env b)
      pure (.sym (.call sa sb))
    | .lett x e₁ e₂ => do
      let v ← eval f env e₁
      eval f ((x, v) :: env) e₂
    | .ite c t el => do
      match ← eval f env c with
      | .bool true => eval f env t
      | .bool false => do setRule (.exp .ifFalse); eval f env el
      | v => throw s!"if of {v.show}"
    | .prim op a b => do
      let va ← eval f env a
      let vb ← eval f env b
      primOp op va vb
    | .put n e => do
      let nv ← eval f env n
      let v ← eval f env e
      let s ← get
      -- (a put through a pointer names the node itself, unresolved, as a put through a handle does)
      let id ← match nv with
        | .ptr p => pure p
        | nv => do pure (resolve s (← toSym nv))
      match v with
      | .thunk tenv body => putNode false id (.thunk ⟨tenv, body, s.space, none, []⟩)
      | v => putNode false id (.cell v)
      pure (.ptr id)
    | .get p => do
      let id ← toPtr (← eval f env p)
      getPart id .nil
    | .getAt p proj => do
      let id ← toPtr (← eval f env p)
      getPart id (← eval f env proj)
    | .force p => do
      let id ← toPtr (← eval f env p)
      forceNamed f none .nil id
    | .forceAt p proj => do
      let id ← toPtr (← eval f env p)
      let pr ← eval f env proj
      let v ← forceNamed f none pr id
      match Value.part pr v with
      | some x => pure x
      | none => throw s!"force of `{id.print}`: no part {pr.projText}"
    | .pointer e => do pure (.ptr (← toSym (← eval f env e)))
    | .thunk b => pure (.thunk (capture env b) b)
    | .poke p e => do
      let id ← toPtr (← eval f env p)
      let v ← eval f env e
      putNode true id (.cell v)
      pure .unit
    | .within sp e => do
      let sym ← toSym (← eval f env sp)
      let saved := (← get).space
      modify fun s => { s with space := some (match saved with | none => sym | some outer => .call outer sym) }
      let r ← eval f env e
      modify fun s => { s with space := saved }
      pure r
    | .lam x b => pure (.clo (capture env b) x b)
    | .fix g x b => pure (.recClo (capture env b) g x b)
    | .app fn a => do
      let vf ← eval f env fn
      let va ← eval f env a
      match vf with
      | .clo cenv x b => eval f ((x, va) :: cenv) b
      | .recClo cenv g x b => eval f ((x, va) :: (g, vf) :: cenv) b
      | v => throw s!"application of {v.show}"
    | .pair a b => do
      let va ← eval f env a
      let vb ← eval f env b
      pure (.pair va vb)
    | .fst e => do
      match ← eval f env e with
      | .pair a _ => pure a
      | v => throw s!"fst of {v.show}"
    | .snd e => do
      match ← eval f env e with
      | .pair _ b => pure b
      | v => throw s!"snd of {v.show}"
    | .nil => pure .nil
    | .cons h t => do
      let vh ← eval f env h
      let vt ← eval f env t
      pure (.cons vh vt)
    | .caseList e en h t ec => do
      match ← eval f env e with
      | .nil => eval f env en
      | .cons vh vt => do setRule (.exp .caseCons); eval f ((t, vt) :: (h, vh) :: env) ec
      | v => throw s!"case of {v.show}"
    | .none => pure .none
    | .some e => do pure (.some (← eval f env e))
    | .caseOpt e en x es => do
      match ← eval f env e with
      | .none => eval f env en
      | .some v => do setRule (.exp .caseSome); eval f ((x, v) :: env) es
      | v => throw s!"case of {v.show}"
    | .symTag a b => do
      let sa ← toSym (← eval f env a)
      let sb ← toSym (← eval f env b)
      pure (.sym (.tag sa sb))
    | .symLevel a => do pure (.nat (← toSym (← eval f env a)).level)
    | .symOf a => do pure (.sym (← toSym (← eval f env a)))
    | .peek p d => do
      let id ← toPtr (← eval f env p)
      let dv ← eval f env d
      match getNode (← get).g id with
      | some (.cell v) => pure v
      | _ => pure dv

/-- Force the thunk named `id`: by a new edge from the running thunk (or the top level), or, for a repair checking one
of its edges, by that edge (`repairing`). A cached result whose trace holds no signaled edge is the answer; one whose
trace does is repaired first; no result, the thunk is evaluated. -/
def forceNamed : Nat → Option Nat → Value → Sym → M σ Value
  | 0, _, _, _ => throw "out of fuel"
  | f + 1, repairing, proj, id => do
    tick
    let t ← thunkNode id
    let m := (← get).metaTime
    let dirty := thunkDirty (← get) id
    let rule : Rule := match t.result with
      | some _ => if dirty then .forceRepair id else .forceHit id
      | none => .forceMiss id
    withRule rule <|
    match t.result with
    | some (rm, r) => do
      -- (the edge of a force that finds a result is made with no AddEdge event, as Fumola's)
      let eid ← match repairing with
        | some x => pure x
        | none => newEdge id m (.force (some (Value.part proj r |>.getD r)) proj)
      ev (.forceBegin eid (some rm))
      if !thunkDirty (← get) id then
        ev (.forceEnd eid)
        pure r
      else
        let nid := nodeId (← get) id
        ev (.repairBegin nid)
        repair f id nid eid t.trace
    | none => do
      let eid ← match repairing with
        | some x => pure x
        | none => do
          let x ← newEdge id m (.force none proj)
          ev (.addEdge x)
          pure x
      ev (.forceBegin eid none)
      evaluate f id eid

/-- Algorithm 1's repair: walk the trace (again, while a walk leaves an edge signaled); all aligned, the cached result
stands; one not, the old trace leaves the graph and a new version is evaluated on the same demand edge. -/
def repair : Nat → Sym → NodeId → Nat → List Nat → M σ Value
  | 0, _, _, _, _ => throw "out of fuel"
  | f + 1, id, nid, demand, trace => withRule (.repairAligned id) do
    if ← repairLoop f trace then
      ev (.repairEnd nid .aligned)
      ev (.forceEnd demand)
      match (← thunkNode id).result with
      | some (_, r) => pure r
      | none => throw "a repaired thunk's result"
    else
      setRule (.repairReevaluated id)
      for eid in trace do removeEdge eid
      tick
      modify fun s =>
        let g := match getNode s.g id with
          | some (.thunk t) => setNode s.g id (.thunk { t with trace := [], result := none })
          | _ => s.g
        { s with g := setVersion g id s.metaTime }
      let m := (← get).metaTime
      logNode id m
      ev (.addNode ⟨some id, m⟩)
      ev (.repairEnd nid .reevaluated)
      evaluate f id demand

def repairLoop : Nat → List Nat → M σ Bool
  | 0, _ => throw "out of fuel"
  | f + 1, trace => do
    if !(← walk f trace) then return false
    if anySignaled (← get) trace then repairLoop f trace else pure true

/-- Each signaled edge checked in order: a get or an allocation against what the name holds now; a force by forcing
its target on the edge's behalf and comparing results, the target all clean. One that holds is aligned again. -/
def walk : Nat → List Nat → M σ Bool
  | 0, _ => throw "out of fuel"
  | _ + 1, [] => pure true
  | f + 1, eid :: rest => do
    let s ← get
    match getEdge s.g eid with
    | none => pure false
    | some edge =>
      if !edge.signaled then walk f rest
      else
        let holds ← match edge.action with
          | .put a => pure (match getNode s.g edge.target with | some n => allocSame a n | none => false)
          | .get seen p => pure (match getNode s.g edge.target with
            | some (.cell now) => (match Value.part p now with | some x => x == seen | none => false)
            | _ => false)
          | .force (some seen) p =>
            match getNode s.g edge.target with
            | some (.thunk _) => do
              let v ← forceNamed f (some eid) p edge.target
              pure ((match Value.part p v with | some x => x == seen | none => false) && !thunkDirty (← get) edge.target)
            | _ => pure false
          | .force none _ => pure false
        if holds then
          setSignaled eid false
          walk f rest
        else pure false

/-- Run a thunk's body: its edges are its trace; at the end the meta-time ticks, the result is cached, and the demand
edge completed (aligned, unless the trace ends with a signaled edge: then signaled). -/
def evaluate : Nat → Sym → Nat → M σ Value
  | 0, _, _ => throw "out of fuel"
  | f + 1, id, demand => withRule (.evaluate id) do
    let t ← thunkNode id
    if (← get).stack.any (·.node == id) then throw s!"`{id.print}` forces itself"
    for eid in t.trace do removeEdge eid
    let s ← get
    let frame : Frame := ⟨id, versionOf s id, s.metaTime, [], s.space⟩
    set { s with stack := frame :: s.stack, space := t.space }
    let v ← eval f t.env t.body
    tick
    let s ← get
    let m := s.metaTime
    match s.stack with
    | [] => throw "the stack"
    | fr :: rest =>
      let trace := fr.ftrace.reverse
      let g := match getNode s.g id with
        | some (.thunk t') => setNode s.g id (.thunk { t' with result := some (m, v), trace })
        | _ => s.g
      set { s with stack := rest, space := fr.savedSpace, g }
      logNode id fr.version
      ev (.forceEnd demand)
      modify fun s => match getEdge s.g demand with
        | some x =>
          let action := match x.action with
            | .force _ p => .force (some (Value.part p v |>.getD v)) p
            | a => a
          let x' : Edge := { x with action, metaTimes := (fr.metaBegin, m), signaled := false }
          { s with g := setEdge s.g demand x' }
        | none => s
      if anySignaled (← get) trace then setSignaled demand true
      ev (.updateEdge demand)
      logEdge demand
      pure v
end

/-- Run a program from the empty graph, with storage `τ`. -/
def runWith (τ : Type) [Store τ] (fuel : Nat) (e : Exp) : Except String (Value × State τ) := (eval fuel [] e).run {}

/-- Run a program with the specification's storage. -/
def run (fuel : Nat) (e : Exp) : Except String (Value × State ListGraph) := runWith ListGraph fuel e

/-- A program's history, or its error. -/
def historyOf (e : Exp) (fuel : Nat := 100000) : Except String History := (run fuel e).map (·.2.history)

def eventsOf (e : Exp) (fuel : Nat := 100000) : Option (List (Nat × Event)) :=
  match historyOf e fuel with
  | .ok h => some h.events
  | .error _ => none

end Adapton
