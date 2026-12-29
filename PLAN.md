# Plan

This plan goes from what the code does now to a Lean standard for adapton-consensus. Revise it as the work goes.

## Done (2026-12-14)

- The core calculus, the runnable graphical semantics, and the history with its JSON (`AdaptonLean/Core/`).
- Derivations as data. The history is a function of the derivation (`AdaptonLean/Core/Deriv.lean`).
- Fumola's pinned histories as kernel-checked theorems (`AdaptonLean/Tests/Kernel.lean`).
- Agreement with adapton-ml on those programs, checked by hand with adapton-consensus's comparator.
- Both of adapton-consensus's experiments (standard version 2), agreeing with the standard in its CI (section 2).

## 1. Judgments on derivations

Today a derivation records the rules and what they log, but not the states each rule goes between. The steps:

- Add each rule instance's judgment, the state before and after (or the parts of them it reads and writes).
- Add `Valid : Deriv → Prop`, which checks every instance against its rule.
- Then prove the first theorems about derivations themselves:
  - soundness: the evaluator's derivations are valid;
  - determinism: a program and a starting state have at most one valid derivation, and so one history.

The rules then read as the graphical semantics, on paper: the recipe's figures, with the history as their output.

## 2. The standard's experiments: done (2026-12-14)

The calculus has grown functions, recursion, pairs, lists, options, symbol levels, `peek` and projected gets and
forces. Merge sort (`AdaptonLean/Experiments/MergeSort.lean`) and typecheck (`AdaptonLean/Experiments/Typecheck.lean`,
on `AdaptonLean/Lib/HashTrie.lean` and `AdaptonLean/Lib/Loop.lean`) run in it, and their histories agree with the
standard. adapton-consensus runs this executable as its fourth implementation (see [the drivers](EXAMPLES.md)); typecheck was adopted
as standard version 2, agreed 4 of 4 (Adapton/adapton-consensus#2 and #3). Next:

- propose making the standard the Lean evaluator's output, with the JSON file kept as a cache.

## 3. Theorems worth having

- **From-scratch consistency:** after any edits, a demanded thunk's repaired result equals a from-scratch evaluation's.
  This is Adapton's main correctness claim.
- **History well-formedness:**
  - meta-times never decrease;
  - edge ids are fresh;
  - each `forceEnd` closes the innermost open `forceBegin`;
  - every signaled edge is aligned or removed before its source's force returns.
- **Facts the implementations rely on:**
  - a matched put changes nothing but one allocation edge;
  - a poke of an equal value changes nothing.

## Not here, on purpose

There is no CI check against the other implementations. That belongs in adapton-consensus, as for the others. This
repository's CI builds it and checks its theorems.
