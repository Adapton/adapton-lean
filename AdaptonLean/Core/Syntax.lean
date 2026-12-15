/-
The core calculus: Fumola's core, with Adapton's primitives. Read this file first.

It defines the four types everything else is about: `Sym` (names), `Prim` (primitive operations), `Exp` (expressions:
the programs) and `Value` (what expressions evaluate to), with value equality, the variables an expression mentions
(what a thunk captures), and how a value prints in a history. Projections of values are in Projection.lean; how an
expression runs is in Engine.lean.

A symbol is a name (Fumola: `3`, `` `name ``, `s(t)`, `` s-`tag ``). A value is a natural, a boolean, unit, a symbol, a
pointer (a node's full name), a thunk (a suspended expression with the bindings its body names), a function, a pair, a
list or an option. The language around Adapton's primitives is a small functional one (lets, conditionals, functions
and recursion, pairs, lists, options); Adapton's primitives are expressions too:

- `put n e`: put the value of `e` under the name `n` in the current space (Fumola: `n := e`); a thunk value makes a thunk
  node, any other value a cell. Its value is the pointer.
- `get p`: read the cell `p` points to (Fumola: `@p`).
- `force p`: force the thunk `p` points to (Fumola: `force p`).
- `getAt p proj`, `forceAt p proj`: the same, depending on one part of the value only (Projection.lean).
- `thunk e`: a suspended computation (Fumola: `thunk { e }`), capturing the bindings `e` names (Fumola's rule since
  Adapton/fumola#162: a thunk captures only what its body mentions).
- `poke p e`: write the cell `p` points to without an allocation edge (Fumola: `A.poke`).
- `peek p d`: read a cell without an edge (Fumola: `A.peek`).
- `within s e`: evaluate `e` with the current space extended by `s` (Fumola: `do within space s { e }`).
- `timed l e`: evaluate `e` as a timed span labelled `l` (Fumola: `A.timeBegin(l); e; A.timeEnd(l)`; adapton-ml:
  `Engine.timed`). It takes no meta-time; the history shows where it begins and ends (`timeBegin`, `timeEnd`), and the
  end carries the counts of the graphical rules' instances within it (Deriv.lean's `Counts`).
-/
namespace Adapton

/-! ## Names and primitive operations -/

/-- A name: a natural, a piece of text, one symbol applied to another, or a symbol tagged by another. -/
inductive Sym where
  | nat (n : Nat)
  | text (s : String)
  | call (f a : Sym)
  | tag (s t : Sym)
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- The printed form, as the implementations print a symbol in a history: `3`, `name`, `f(a)`, `s-t`. -/
def Sym.print : Sym → String
  | .nat n => toString n
  | .text s => s
  | .call f a => f.print ++ "(" ++ a.print ++ ")"
  | .tag s t => s.print ++ "-" ++ t.print

/-- Primitive operations on values. -/
inductive Prim where
  | add | sub | lt | le | eq | mul | div | mod
  /-- two symbols in adapton-ml's order (`Symbol.compare`: the hash as OCaml's 63-bit signed int, then the structure) -/
  | symLt
  /-- two names' printed forms joined, as one text symbol (OCaml: `Symbol.text (a ^ b)`) -/
  | textCat
  /-- bit `i` of a symbol's hash (SipHash-1-3 of its printed form), bit 0 the lowest: a hash trie's path -/
  | hashBit
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Expressions and values -/

/-- Expressions. -/
inductive Exp where
  | var (x : String)
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  | sym (s : Sym)
  | symCall (f a : Exp)
  | lett (x : String) (e₁ e₂ : Exp)
  | ite (c t e : Exp)
  | prim (op : Prim) (a b : Exp)
  | put (name e : Exp)
  | get (p : Exp)
  | force (p : Exp)
  | thunk (e : Exp)
  | poke (p e : Exp)
  | within (s e : Exp)
  /-- a function of `x` -/
  | lam (x : String) (e : Exp)
  | app (f a : Exp)
  /-- a recursive function: `f` names itself in `e` -/
  | fix (f x : String) (e : Exp)
  | pair (a b : Exp)
  | fst (e : Exp)
  | snd (e : Exp)
  | nil
  | cons (h t : Exp)
  /-- `case e of [] => enil | h :: t => econs` -/
  | caseList (e enil : Exp) (h t : String) (econs : Exp)
  | none
  | some (e : Exp)
  /-- `case e of none => enone | some x => esome` -/
  | caseOpt (e enone : Exp) (x : String) (esome : Exp)
  /-- `s-t`: a symbol tagged by another (Fumola: s-`tag) -/
  | symTag (s t : Exp)
  /-- a symbol's level, as Fumola's `prim "symbolLevel"` packs it -/
  | symLevel (s : Exp)
  /-- read a cell without recording an edge (Fumola: `A.peek`), or the default when no cell is there -/
  | peek (p dflt : Exp)
  /-- a number or symbol as a symbol (Fumola writes a natural as a symbol directly: `3`) -/
  | symOf (e : Exp)
  /-- `E[get p]` for the projection `E` that `proj` evaluates to (see Projection.lean): the edge records the projection
  and depends on that part alone (adapton-ml: `get_at`) -/
  | getAt (p proj : Exp)
  /-- `E[force p]`, likewise (adapton-ml: `force_at`) -/
  | forceAt (p proj : Exp)
  /-- the cell named `e` alone, in no space, as a pointer, with no effect (Fumola: `A.pointer`; adapton-ml: `cell_at`) -/
  | pointer (e : Exp)
  /-- `e` as a timed span labelled `l` (adapton-ml: `Engine.timed l`): no meta-time passes at its ends -/
  | timed (l : String) (e : Exp)
  deriving Repr, BEq, Inhabited

/-- Values. A thunk's environment holds the bindings its body names, in the order the body first names them. -/
inductive Value where
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  | sym (s : Sym)
  | ptr (p : Sym)
  | thunk (env : List (String × Value)) (body : Exp)
  /-- a function value: the bindings its body names, its parameter, its body -/
  | clo (env : List (String × Value)) (x : String) (body : Exp)
  /-- a recursive function value, `f` its own name -/
  | recClo (env : List (String × Value)) (f x : String) (body : Exp)
  | pair (a b : Value)
  | nil
  | cons (h t : Value)
  | none
  | some (v : Value)
  deriving Repr, Inhabited

/-! ## Operations on values and expressions -/

mutual
/-- Equal values: structurally (a total definition, so that the kernel can decide it, where a derived one for this
nested type is not). Two thunks are equal when their bodies and their captured bindings are. -/
def Value.beq : Value → Value → Bool
  | .nat a, .nat b => a == b
  | .bool a, .bool b => a == b
  | .unit, .unit => true
  | .sym a, .sym b => a == b
  | .ptr a, .ptr b => a == b
  | .thunk e₁ b₁, .thunk e₂ b₂ => Value.envBeq e₁ e₂ && b₁ == b₂
  | .clo e₁ x₁ b₁, .clo e₂ x₂ b₂ => Value.envBeq e₁ e₂ && x₁ == x₂ && b₁ == b₂
  | .recClo e₁ f₁ x₁ b₁, .recClo e₂ f₂ x₂ b₂ => Value.envBeq e₁ e₂ && f₁ == f₂ && x₁ == x₂ && b₁ == b₂
  | .pair a₁ b₁, .pair a₂ b₂ => Value.beq a₁ a₂ && Value.beq b₁ b₂
  | .nil, .nil => true
  | .cons h₁ t₁, .cons h₂ t₂ => Value.beq h₁ h₂ && Value.beq t₁ t₂
  | .none, .none => true
  | .some a, .some b => Value.beq a b
  | _, _ => false

def Value.envBeq : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (x, v) :: r, (y, w) :: t => x == y && Value.beq v w && Value.envBeq r t
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

/-- The variables an expression mentions, each once, in the order first mentioned (a binder's own mentions count too,
so this is the free variables or a few more, as Fumola's `closure_env`). -/
def Exp.mentions : Exp → List String
  | .var x => [x]
  | .nat _ | .bool _ | .unit | .sym _ => []
  | .symCall f a | .prim _ f a | .put f a | .poke f a | .within f a => (f.mentions ++ a.mentions).eraseDups
  | .lett _ e₁ e₂ => (e₁.mentions ++ e₂.mentions).eraseDups
  | .ite c t e => (c.mentions ++ t.mentions ++ e.mentions).eraseDups
  | .get p | .force p | .thunk p | .lam _ p | .fix _ _ p | .fst p | .snd p => p.mentions
  | .app f a | .pair f a | .cons f a => (f.mentions ++ a.mentions).eraseDups
  | .nil | .none => []
  | .caseList e n _ _ c | .caseOpt e n _ c => (e.mentions ++ n.mentions ++ c.mentions).eraseDups
  | .some p | .symLevel p | .symOf p => p.mentions
  | .symTag a b | .peek a b | .getAt a b | .forceAt a b => (a.mentions ++ b.mentions).eraseDups
  | .pointer p | .timed _ p => p.mentions

mutual
/-- A value as text, for a history: as each implementation prints its own values. -/
def Value.show : Value → String
  | .nat n => toString n
  | .bool b => toString b
  | .unit => "()"
  | .sym s => "`" ++ s.print
  | .ptr p => "@" ++ p.print
  | .thunk env _ => "thunk(" ++ Value.showEnv env ++ ")"
  | .clo _ _ _ | .recClo _ _ _ _ => "<fun>"
  | .pair a b => "(" ++ a.show ++ ", " ++ b.show ++ ")"
  | .nil => "[]"
  | .cons h t => h.show ++ " :: " ++ t.show
  | .none => "None"
  | .some v => "Some(" ++ v.show ++ ")"

/-- A thunk's captured bindings as text: `x = v, y = w`. -/
def Value.showEnv : List (String × Value) → String
  | [] => ""
  | [(x, v)] => x ++ " = " ++ v.show
  | (x, v) :: rest => x ++ " = " ++ v.show ++ ", " ++ Value.showEnv rest
end

end Adapton
