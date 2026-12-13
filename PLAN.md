# Plan

This plan goes from what the code does now to a Lean standard for adapton-consensus. Revise it as the work goes.

## Done (2026-12-13)

- The core calculus, the runnable graphical semantics, and the history with its JSON.
- Derivations as data. The history is a function of the derivation.
- Fumola's pinned histories as kernel-checked theorems.
- Agreement with adapton-ml on those programs, checked by hand with adapton-consensus's comparator.

## 1. Judgments on derivations

Today a derivation records the rules and what they log, but not the states each rule goes between. The steps:

- Add each rule instance's judgment, the state before and after (or the parts of them it reads and writes).
- Add `Valid : Deriv → Prop`, which checks every instance against its rule.
- Then prove the first theorems about derivations themselves:
  - soundness: the evaluator's derivations are valid;
  - determinism: a program and a starting state have at most one valid derivation, and so one history.

The rules then read as the graphical semantics, on paper: the recipe's figures, with the history as their output.

## 2. The standard experiment

Run adapton-consensus's merge sort in the calculus. The calculus needs:

- functions and recursion;
- data (pairs, variants, and so lists and level trees);
- symbols' hashes and levels, which means SipHash-1-3 over the printed form, as all three implementations compute them.

Then:

- port Fumola's merge sort;
- add an `adapton-lean` driver to adapton-consensus as a fourth implementation;
- once it agrees, propose making the standard the Lean evaluator's output, with the JSON file kept as a cache of it.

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
