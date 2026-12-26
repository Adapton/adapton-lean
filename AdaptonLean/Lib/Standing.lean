import AdaptonLean.Core.Engine

/-!
Experimental standing demands. A session is editor bookkeeping over the
ordinary evaluator. Registration is ordered, including duplicate roots.
Evaluation errors propagate through M and terminate the run. Reading an
inactive registration returns none without running the evaluator.
-/
namespace Adapton.Standing

/-- The session parameter keeps handles local to the editor program. -/
structure Group (s : Type) where
  private mk ::
  private id : Nat

/-- A unique registration in this session. -/
structure Observer (s : Type) where
  private mk ::
  private id : Nat

structure Registry (s : Type) where
  private mk ::
  private next : Nat
  private live : List (Nat × Nat × Sym)

abbrev Editor (σ s : Type) [Store σ] := StateT (Registry s) (M σ)

variable {σ s α : Type} [Store σ]

private def outside : M σ Unit := do
  let st ← get
  -- Measuring a batch opens a span, but does not enter the evaluator.
  let editorOnly := st.open_.all fun entry =>
    match entry.1 with
    | .top | .span _ _ _ => true
    | _ => false
  unless st.stack.isEmpty && editorOnly do
    throw "standing operation outside editor"

/-- Run an editor script with fresh registration identities. -/
def run (program : ∀ tag : Type, Editor σ tag α) : M σ α := do
  outside
  let (answer, _) ← (program Unit).run ⟨0, []⟩
  return answer

/-- Create an empty group. -/
def group : Editor σ s (Group s) := do
  liftM (outside (σ := σ))
  let r : Registry s ← get
  set ({r with next := r.next + 1} : Registry s)
  return ⟨r.next⟩

private def demand (fuel : Nat) (root : Sym) : M σ Value := do
  outside
  eval fuel [] (.force (.sym root))

/-- Force now and append a registration only after success. -/
def observe (g : Group s) (root : Sym) (fuel := 100000) : Editor σ s (Observer s) := do
  let _ ← liftM (demand (σ := σ) fuel root)
  let r : Registry s ← get
  set ({next := r.next + 1, live := r.live ++ [(g.id, r.next, root)]} : Registry s)
  return ⟨r.next⟩

/-- Run the group's live demands in registration order. -/
def stabilize (g : Group s) (fuel := 100000) : Editor σ s Unit := do
  liftM (outside (σ := σ))
  let r : Registry s ← get
  for (gid, _, root) in r.live do
    if gid == g.id then
      let _ ← liftM (demand (σ := σ) fuel root)
      pure ()

/-- Force immediately, even before stabilization. -/
def value (o : Observer s) (fuel := 100000) : Editor σ s (Option Value) := do
  liftM (outside (σ := σ))
  let r : Registry s ← get
  match r.live.find? (fun t => t.2.1 == o.id) with
  | some (_, _, root) => return some (← liftM (demand (σ := σ) fuel root))
  | none => return none

/-- Remove only the given registration. Releasing twice is harmless. -/
def release (o : Observer s) : Editor σ s Unit := do
  liftM (outside (σ := σ))
  modify fun r => {r with live := r.live.filter (fun t => t.2.1 != o.id)}

end Adapton.Standing
