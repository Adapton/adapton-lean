/-
A little notation for writing programs in the core calculus, used by the library (Lib/) and the experiments
(Experiments/). Each helper is a Lean function that builds an `Exp`; none adds anything to the calculus.

A calculus program in this repository is written in one shape: a list of named functions, `(name, expression)`, bound in
order by `lets`, then the program's body, which calls them by name (`ap (v "name") [args]`). Each Lib/ file and each
experiment gives its functions as such a list (`Lists.fns`, `HashTrie.fns`, `Loop.fns`, ...), and a program binds the
lists it needs, the ones a list depends on first.

Tuples are nested pairs (`tup`, read back by `tupAt`); a record is a tuple, read by a helper per field.
-/
import AdaptonLean.Core.Engine

namespace Adapton.Notation
open Exp

/-! ## Variables, literals, functions -/

def v (x : String) : Exp := var x
def txt (s : String) : Exp := sym (.text s)
def n (k : Nat) : Exp := nat k
def fn : List String → Exp → Exp
  | [], b => b
  | x :: xs, b => lam x (fn xs b)
/-- a recursive function of several arguments, curried -/
def rfn (f : String) : List String → Exp → Exp
  | [], b => b
  | x :: xs, b => fix f x (fn xs b)
/-- `f a b ...`, curried -/
def ap (f : Exp) (args : List Exp) : Exp := args.foldl app f

/-! ## Tuples and lets -/

/-- `(a, b, ...)`, as nested pairs `(a, (b, ...))` -/
def tup : List Exp → Exp
  | [] => unit
  | [a] => a
  | a :: rest => pair a (tup rest)
/-- the `i`th of a `k`-tuple, from 0 (not an Adapton projection: those are Projection.lean's) -/
def tupAt (e : Exp) : Nat → Nat → Exp
  | 0, 1 => e
  | 0, _ => fst e
  | i + 1, k => tupAt (snd e) i (k - 1)
def lets : List (String × Exp) → Exp → Exp
  | [], b => b
  | (x, e) :: r, b => lett x e (lets r b)
/-- `let (x₁, …, xₖ) = e in b` -/
def destr (xs : List String) (e : Exp) (b : Exp) : Exp :=
  let t := "$" ++ ",".intercalate xs
  lett t e (lets ((List.range xs.length).zip xs |>.map fun (i, x) => (x, tupAt (v t) i xs.length)) b)

/-! ## Arithmetic, comparisons, booleans, options, lists -/

def add (a b : Exp) : Exp := prim .add a b
def sub (a b : Exp) : Exp := prim .sub a b
def lt (a b : Exp) : Exp := prim .lt a b
def le (a b : Exp) : Exp := prim .le a b
def eq (a b : Exp) : Exp := prim .eq a b
def not_ (a : Exp) : Exp := ite a (bool false) (bool true)
def and_ (a b : Exp) : Exp := ite a b (bool false)
def or_ (a b : Exp) : Exp := ite a (bool true) b
/-- the value in an option known to be `some` -/
def oget (e : Exp) : Exp := caseOpt e unit "$o" (v "$o")
def hd (e : Exp) : Exp := caseList e unit "$h" "$t" (v "$h")

/-! ## Projection paths -/

/-- a projection path, as a list of step values (see Projection.lean) -/
def path : List Exp → Exp
  | [] => nil
  | s :: rest => cons s (path rest)
/-- the projection step: in a list of pairs, the value under `k` -/
def keyStep (k : Exp) : Exp := pair (n 2) k

/-! ## Adapton idioms -/

/-- `force (name := thunk { f(arg) })`: a memoized call, the thunk naming only `f` and its argument -/
def memo (name : Exp) (f : String) (arg : Exp) : Exp :=
  lett "$a" arg (force (put name (thunk (app (v f) (v "$a")))))
/-- `name := thunk { f(arg) }`, not forced -/
def thunkPut (name : Exp) (f : String) (arg : Exp) : Exp :=
  lett "$a" arg (put name (thunk (app (v f) (v "$a"))))
/-- `Counters.add(name, k)`: the counter's cell, named by the counter alone, read without an edge and poked -/
def counterAdd (name : String) (k : Exp) : Exp := poke (txt name) (add k (peek (txt name) (n 0)))

/-- a symbol's level unit, as an expression: whole level k is k times this -/
def levelUnitE : Exp := n levelUnit

end Adapton.Notation
