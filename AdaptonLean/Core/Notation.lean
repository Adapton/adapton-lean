/-
A little notation for writing programs in the core calculus, shared by the library (Lib/) and the experiments
(Experiments/): variables, symbols, functions and their application, tuples and projections, lets, arithmetic and
comparisons, and the memoized call. Split out of MergeSort.lean, where it began.
-/
import AdaptonLean.Core.Engine

namespace Adapton.Notation
open Exp

/-! ## A little notation for writing programs -/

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
def ap (f : Exp) (args : List Exp) : Exp := args.foldl app f
def tup : List Exp → Exp
  | [] => unit
  | [a] => a
  | a :: rest => pair a (tup rest)
/-- the `i`th of an `k`-tuple -/
def proj (e : Exp) : Nat → Nat → Exp
  | 0, 1 => e
  | 0, _ => fst e
  | i + 1, k => proj (snd e) i (k - 1)
def lets : List (String × Exp) → Exp → Exp
  | [], b => b
  | (x, e) :: r, b => lett x e (lets r b)
/-- `let (x₁, …, xₖ) = e in b` -/
def destr (xs : List String) (e : Exp) (b : Exp) : Exp :=
  let t := "$" ++ ",".intercalate xs
  lett t e (lets ((List.range xs.length).zip xs |>.map fun (i, x) => (x, proj (v t) i xs.length)) b)
def add (a b : Exp) : Exp := prim .add a b
def sub (a b : Exp) : Exp := prim .sub a b
def lt (a b : Exp) : Exp := prim .lt a b
def le (a b : Exp) : Exp := prim .le a b
def eq (a b : Exp) : Exp := prim .eq a b
def not_ (a : Exp) : Exp := ite a (bool false) (bool true)
def and_ (a b : Exp) : Exp := ite a b (bool false)
/-- the value in an option known to be `some` -/
def oget (e : Exp) : Exp := caseOpt e unit "$o" (v "$o")
def hd (e : Exp) : Exp := caseList e unit "$h" "$t" (v "$h")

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
