/-
Projections: a part of a value, named by a path, so that an edge can depend on that part alone (adapton-ml's `Proj`,
used by its `get_at` and `force_at`; here the expressions `Exp.getAt` and `Exp.forceAt`).

Read after Syntax.lean. The engine (Engine.lean) calls `Value.part` to read the part an edge saw, to re-apply its
projection to a changed value when signaling, and to compare parts in a repair; a history prints a projection with
`Value.projText`.

Every function here recurses on fuel (a natural), never on the value: the kernel reduces fuel recursion over this nested
type quickly, where structural recursion on `Value` ran it out of memory on the theorems in Tests/Kernel.lean.
-/
import AdaptonLean.Core.Syntax

namespace Adapton

/-! ## Projections

A projection is data: a path of steps, each a value, applied left to right (adapton-ml's `Proj`, for this calculus's
values, whose tuples are nested pairs):
- `0`: the first of a pair;
- `1`: the second of a pair;
- `(2, k)`: in a list of pairs, `some v` for the first `(k', v)` with `k'` equal to `k`, or `none`;
- `(3, [p, q, ...])`: several projections of the same value, their parts as a list.
The empty path (`[]`) is the whole value. A value without the shape a step expects has no part: then the part counts as
changed. -/

/-- In a list of pairs, the value paired with the first key equal to `k`, as an option; `none` (no part) for a value
that is not a list of pairs. (Recursion on fuel, a natural, as the evaluator's: the kernel reduces it where recursion on
a value, a nested inductive, it does not.) -/
def Value.assocPart (k : Value) : Nat → Value → Option Value
  | 0, _ => Option.none
  | _ + 1, .nil => Option.some Value.none
  | f + 1, .cons (.pair k' v) rest => if Value.beq k k' then Option.some (Value.some v) else Value.assocPart k f rest
  | _, _ => Option.none

mutual
/-- `projectF fuel path v`: the steps of `path`, applied to `v` left to right. -/
def Value.projectF : Nat → Value → Value → Option Value
  | 0, _, _ => Option.none
  | _ + 1, .nil, v => Option.some v
  | f + 1, .cons s rest, v => match Value.projectStepF f s v with
    | Option.some w => Value.projectF f rest w
    | Option.none => Option.none
  | _, _, _ => Option.none

/-- One step (`0`, `1`, `(2, k)` or `(3, paths)`) applied to a value. -/
def Value.projectStepF : Nat → Value → Value → Option Value
  | 0, _, _ => Option.none
  | _ + 1, .nat 0, .pair a _ => Option.some a
  | _ + 1, .nat 1, .pair _ b => Option.some b
  | f + 1, .pair (.nat 2) k, l => Value.assocPart k f l
  | f + 1, .pair (.nat 3) ps, v => Value.projectPickF f ps v
  | _, _, _ => Option.none

/-- A pick, `(3, paths)`: each path applied to the same value, the parts as a list. -/
def Value.projectPickF : Nat → Value → Value → Option Value
  | 0, _, _ => Option.none
  | _ + 1, .nil, _ => Option.some .nil
  | f + 1, .cons p ps, v => match Value.projectF f p v, Value.projectPickF f ps v with
    | Option.some a, Option.some r => Option.some (.cons a r)
    | _, _ => Option.none
  | _, _, _ => Option.none
end

/-- The part of `v` that the path `p` projects. Its fuel bounds a path's length, a leaf's length and the nesting of
picks; a projection that needs more has no part (so counts as changed), never a wrong one. -/
def Value.project (p v : Value) : Option Value := Value.projectF 100000 p v

/-- `Value.project`, with the empty path (every unprojected edge's) answered at once. -/
def Value.part (p v : Value) : Option Value := match p with
  | .nil => Option.some v
  | p => Value.project p v

mutual
/-- A projection as text: `.0`, `.1`, `{k}`, `(p, q)`, one after another, as adapton-ml writes its own. -/
def Value.projText : Value → String
  | .cons s rest => Value.projStepText s ++ Value.projText rest
  | _ => ""

def Value.projStepText : Value → String
  | .nat i => "." ++ toString i
  | .pair (.nat 2) k => "{" ++ k.show ++ "}"
  | .pair (.nat 3) ps => "(" ++ Value.projPickText ps ++ ")"
  | v => "?" ++ v.show

def Value.projPickText : Value → String
  | .nil => ""
  | .cons p .nil => Value.projText p
  | .cons p ps => Value.projText p ++ ", " ++ Value.projPickText ps
  | _ => ""
end

end Adapton
