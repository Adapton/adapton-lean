/-
Derivations as data: a derivation tree of the graphical semantics, and the history read off it.

A derivation is a rule instance: which rule, and its body -- the history entries the rule's own step logs, in order,
interleaved with the derivations of its premises (the sub-evaluations and engine steps it depends on), in the order
they happen. The history of a run is then a function of its derivation alone (`Deriv.history`): its entries, read in
order. The evaluator (Engine.lean) builds the derivation as it runs and keeps no other log, so every history it
reports is, by construction, the history of a derivation.

What a derivation does not yet carry is the judgment at each node (states before and after) and a validity predicate
checking each rule instance against them; that is the next step toward proving theorems about derivations themselves
rather than about particular runs (see PLAN.md).

A timed span is a rule instance too (`Rule.span`): the history reads its `timeBegin` and `timeEnd` events off it, and
the counts its `timeEnd` carries are its premise's graphical rule instances (`Counts`). So both the history and the
counts are functions of the derivation.

The file, in order: the rules (`ExpRule`, `Rule`); derivations (`Deriv`, `Item`, `Entry`); a derivation's rule
instances (`Deriv.rules`) and the counts within a span (`Counts`, `Deriv.counts`); the history read off a derivation
(`Deriv.history`); and two outlines for people to read, the whole derivation (`Deriv.outline`) and its graphical part
alone (`Deriv.engineOutlineOnto`, the `derivation-engine` files in examples/).
-/
import AdaptonLean.Core.History

namespace Adapton

/-! ## Rules -/

/-- The rules for the expression forms: one per form of `Exp`, and two for each branching form (`ifTrue`/`ifFalse`,
`caseNil`/`caseCons`, `caseNone`/`caseSome`). -/
inductive ExpRule where
  | var | nat | bool | unit | sym | symCall | lett | ifTrue | ifFalse | prim | put | get | force | thunk | poke | within
  | lam | app | fix | pair | fst | snd | nil | cons | caseNil | caseCons
  | none | some | caseNone | caseSome | symTag | symLevel | peek | symOf
  | getAt | forceAt | pointer | timed
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The rules: an expression form's, or the engine's (each naming the node it acts on). -/
inductive Rule where
  /-- the whole run -/
  | top
  | exp (r : ExpRule)
  /-- a put that makes a new version (and its allocation edge) -/
  | putNew (n : Sym)
  /-- a put of what the name already holds: an allocation edge only -/
  | putMatch (n : Sym)
  /-- a poke that makes a new version -/
  | pokeNew (n : Sym)
  /-- a poke of what the cell already holds: nothing -/
  | pokeMatch (n : Sym)
  /-- signaling from a node a put or poke changed -/
  | signal (n : Sym)
  /-- a force answered by a clean cached result -/
  | forceHit (n : Sym)
  /-- a force of a cached result with a signaled trace: repair -/
  | forceRepair (n : Sym)
  /-- a force with no cached result: evaluation -/
  | forceMiss (n : Sym)
  /-- a repair whose edges all realigned -/
  | repairAligned (n : Sym)
  /-- a repair that found an edge misaligned, and re-evaluated -/
  | repairReevaluated (n : Sym)
  /-- a thunk's body run -/
  | evaluate (n : Sym)
  /-- a timed span labelled `label`, from meta-time `mBegin` to `mEnd` (equal unless steps ran within it): its premise
  is the derivation of the expression timed. Its `timeBegin` and `timeEnd` events are not in its body: the history
  reads them off the rule (`Deriv.entriesOnto`), the end's counts the premise's (`Counts`). -/
  | span (label : String) (mBegin mEnd : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Derivations, and the history read off one -/

/-- A history entry: an event, a node as it stood, or an edge as it stood, each at its meta-time. -/
inductive Entry where
  | event (m : Nat) (e : Event)
  | node (m : Nat) (id : NodeId) (n : HNode)
  | edge (m : Nat) (id : Nat) (e : HEdge)
  deriving Repr, BEq, DecidableEq, Inhabited

mutual
/-- A rule instance: its rule, and its body, in order. -/
inductive Deriv where
  | node (rule : Rule) (body : List Item)
  deriving Repr, Inhabited

/-- An item of a rule instance's body: an entry its own step logs, or a premise's derivation. -/
inductive Item where
  | log (e : Entry)
  | sub (d : Deriv)
  deriving Repr, Inhabited
end

/-! ## The rule instances in a derivation -/

mutual
/-- The rule instances in a derivation, in order (pre-order), before `acc`. -/
def Deriv.rulesOnto : Deriv → List Rule → List Rule
  | .node r body, acc => r :: Item.rulesOnto body acc

def Item.rulesOnto : List Item → List Rule → List Rule
  | [], acc => acc
  | .log _ :: rest, acc => Item.rulesOnto rest acc
  | .sub d :: rest, acc => d.rulesOnto (Item.rulesOnto rest acc)
end

/-- The rule instances in a derivation, in order (pre-order). -/
def Deriv.rules (d : Deriv) : List Rule := d.rulesOnto []

/-! ## The counts within a span

What adapton-ml counts (its `Engine.stats`), as instances of the graphical rules. Each counter is incremented in one
place in adapton-ml's engine.ml, and each place is one rule here:

- puts: `cell`, `put` and `thunk` (not `poke`), each one call of `put_node`: the rules `Put-new` and `Put-match`;
- gets: `get_at` (and `get`, which calls it): the expression rules `E-get` and `E-getAt`;
- forces: `force` and `force_at`, the program's own forces, not the forces a repair makes on an edge's behalf: the
  expression rules `E-force` and `E-forceAt` (a repair's forces are `Force-*` instances under `Repair-*`, no `E-force`);
- misses: `force_slot` finding no cached result, whoever forced it: `Force-miss`;
- re-evaluations: `repair` finding an edge that does not hold: `Repair-reevaluated`;
- reuses: `force_slot` finding a clean cached result, and `repair` realigning every edge: `Force-hit` and
  `Repair-aligned`.
-/

/-- The six counts, in the order a `timeEnd` event carries them. -/
structure Counts where
  puts : Nat := 0
  gets : Nat := 0
  forces : Nat := 0
  misses : Nat := 0
  reevals : Nat := 0
  reuses : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def Counts.toList (c : Counts) : List Nat := [c.puts, c.gets, c.forces, c.misses, c.reevals, c.reuses]

/-- One rule instance's contribution to the counts. -/
def Rule.count (c : Counts) : Rule → Counts
  | .putNew _ | .putMatch _ => { c with puts := c.puts + 1 }
  | .exp .get | .exp .getAt => { c with gets := c.gets + 1 }
  | .exp .force | .exp .forceAt => { c with forces := c.forces + 1 }
  | .forceMiss _ => { c with misses := c.misses + 1 }
  | .repairReevaluated _ => { c with reevals := c.reevals + 1 }
  | .forceHit _ | .repairAligned _ => { c with reuses := c.reuses + 1 }
  | _ => c

/-- The counts of the rule instances in a derivation. -/
def Deriv.counts (d : Deriv) : Counts := d.rules.foldl Rule.count {}

/-- The counts of the rule instances in a rule instance's body. -/
def Item.counts (body : List Item) : Counts := (Item.rulesOnto body []).foldl Rule.count {}

/-- A span's `timeEnd` event: its label, and the counts of its body (the derivation of the expression timed). -/
def spanEnd (label : String) (body : List Item) : Event := .timeEnd label (Item.counts body).toList

/-! ## The history read off a derivation -/

mutual
/-- A derivation's entries, in order, before `acc`. A span's are its `timeBegin`, its body's entries, then its
`timeEnd` with its body's counts. -/
def Deriv.entriesOnto : Deriv → List Entry → List Entry
  | .node (.span l m₀ m₁) body, acc =>
    .event m₀ (.timeBegin l) :: Item.entriesOnto body (.event m₁ (spanEnd l body) :: acc)
  | .node _ body, acc => Item.entriesOnto body acc

def Item.entriesOnto : List Item → List Entry → List Entry
  | [], acc => acc
  | .log e :: rest, acc => e :: Item.entriesOnto rest acc
  | .sub d :: rest, acc => d.entriesOnto (Item.entriesOnto rest acc)
end

/-- A derivation's entries, in order. -/
def Deriv.entries (d : Deriv) : List Entry := d.entriesOnto []

mutual
/-- A derivation's size: its rule instances and their entries. -/
def Deriv.size : Deriv → Nat
  | .node _ body => 1 + Item.size body

def Item.size : List Item → Nat
  | [] => 0
  | .log _ :: rest => 1 + Item.size rest
  | .sub d :: rest => d.size + Item.size rest
end

/-- Entries sorted into a history's three lists, each kept in order. -/
def historyOfEntries (es : List Entry) : History :=
  ⟨es.filterMap (fun | .event m e => some (m, e) | _ => none),
   es.filterMap (fun | .node m id n => some (m, id, n) | _ => none),
   es.filterMap (fun | .edge m id e => some (m, id, e) | _ => none), []⟩

/-- The history a derivation records. -/
def Deriv.history (d : Deriv) : History := historyOfEntries d.entries

/-! ## Outlines, for people to read -/

/-- A rule as an outline prints it: `E-var`, `Put-new name`, `Force-repair name`, ... -/
def Rule.print : Rule → String
  | .top => "Top"
  | .exp r => "E-" ++ (match r with
    | .var => "var" | .nat => "nat" | .bool => "bool" | .unit => "unit" | .sym => "sym" | .symCall => "symCall"
    | .lett => "let" | .ifTrue => "ifTrue" | .ifFalse => "ifFalse" | .prim => "prim" | .put => "put" | .get => "get"
    | .force => "force" | .thunk => "thunk" | .poke => "poke" | .within => "within" | .lam => "lam" | .app => "app"
    | .fix => "fix" | .pair => "pair" | .fst => "fst" | .snd => "snd" | .nil => "nil" | .cons => "cons"
    | .caseNil => "caseNil" | .caseCons => "caseCons" | .none => "none" | .some => "some" | .caseNone => "caseNone"
    | .caseSome => "caseSome" | .symTag => "symTag" | .symLevel => "symLevel" | .peek => "peek"
    | .symOf => "symOf" | .getAt => "getAt" | .forceAt => "forceAt" | .pointer => "pointer" | .timed => "timed")
  | .putNew n => "Put-new " ++ n.print
  | .putMatch n => "Put-match " ++ n.print
  | .pokeNew n => "Poke-new " ++ n.print
  | .pokeMatch n => "Poke-match " ++ n.print
  | .signal n => "Signal " ++ n.print
  | .forceHit n => "Force-hit " ++ n.print
  | .forceRepair n => "Force-repair " ++ n.print
  | .forceMiss n => "Force-miss " ++ n.print
  | .repairAligned n => "Repair-aligned " ++ n.print
  | .repairReevaluated n => "Repair-reevaluated " ++ n.print
  | .evaluate n => "Evaluate " ++ n.print
  | .span l m₀ m₁ => "Span " ++ l ++ " " ++ toString m₀ ++ "-" ++ toString m₁

/-- An event as an outline prints it: its JSON, without the meta-time and the braces. -/
def Event.print : Event → String
  | e => String.ofList ((Event.json (0, e)).toList.drop 16 |>.dropLast)

/-- An event's line in an outline: `· meta-time event`. -/
def eventLine (indent : String) (m : Nat) (e : Event) : String := indent ++ "· " ++ toString m ++ " " ++ e.print

mutual
/-- A derivation as an indented outline: each rule instance, then its body (events only; node and edge records are
left out), one level in. -/
def Deriv.outline (indent : String) : Deriv → List String
  | .node r body => (indent ++ r.print) :: Item.outline (indent ++ "  ") body

def Item.outline (indent : String) : List Item → List String
  | [] => []
  | .log (.event m e) :: rest => eventLine indent m e :: Item.outline indent rest
  | .log _ :: rest => Item.outline indent rest
  | .sub d :: rest => Deriv.outline indent d ++ Item.outline indent rest
end

/-- Whether a rule is an expression form's (else the engine's). -/
def Rule.isExp : Rule → Bool
  | .exp _ => true
  | _ => false

/-- An outline's indentation at `depth`: two spaces a level. -/
def pad (depth : Nat) : String := "".pushn ' ' (2 * depth)

mutual
/-- The graphical part of a derivation as an outline: the engine's rule instances (puts, pokes, signals, forces,
repairs, evaluations) and their events, with the expression rules between them left out (their bodies flattened into
the nearest engine rule), indented by engine depth, before `acc`. A span's `timeEnd` is its body's last line. -/
def Deriv.engineOutlineOnto (depth : Nat) : Deriv → List String → List String
  | .node (.span l m₀ m₁) body, acc =>
    (pad depth ++ (Rule.span l m₀ m₁).print) ::
      Item.engineOutlineOnto (depth + 1) body (eventLine (pad (depth + 1)) m₁ (spanEnd l body) :: acc)
  | .node r body, acc =>
    if r.isExp then Item.engineOutlineOnto depth body acc
    else (pad depth ++ r.print) :: Item.engineOutlineOnto (depth + 1) body acc

def Item.engineOutlineOnto (depth : Nat) : List Item → List String → List String
  | [], acc => acc
  | .log (.event m e) :: rest, acc => eventLine (pad depth) m e :: Item.engineOutlineOnto depth rest acc
  | .log _ :: rest, acc => Item.engineOutlineOnto depth rest acc
  | .sub d :: rest, acc => d.engineOutlineOnto depth (Item.engineOutlineOnto depth rest acc)
end

end Adapton
