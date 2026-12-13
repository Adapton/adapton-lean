# adapton-lean

Adapton's graphical semantics in Lean 4: a small language with Adapton's primitives, an evaluator that runs it over a
demanded computation graph (DCG), and the history it logs, in the shape [adapton-consensus][consensus] standardizes.
Every history comes from a derivation tree.

The aim is for this to become the standard itself. adapton-consensus compares histories from Fumola, adapton-rs and
adapton-ml. A Lean version can do the same and also prove things about them.

## What is here

- `AdaptonLean/Syntax.lean`: the core calculus, which is Fumola's core with Adapton's primitives. A program can put a
  cell or a thunk under a name, get, force, poke, make a thunk (capturing only the variables its body names), and run
  inside a space.
- `AdaptonLean/Engine.lean`: the graphical semantics, runnable. The pieces are put, signal, force, repair (Algorithm 1)
  and evaluate, step for step as Fumola's graphical engine in history mode does them, and as adapton-rs and adapton-ml
  do them too. Recursion is on fuel, so every function is total, and running out of fuel is an error, never a wrong
  answer.
- `AdaptonLean/Deriv.lean`: derivations as data. A derivation is a tree of rule instances (`Put-new`, `Signal`,
  `Force-repair`, `Repair-reevaluated`, `Evaluate`, one rule per expression form, and so on). Each rule's body is the
  entries its own step logs, interleaved in order with its premises' derivations. The evaluator builds the derivation
  as it runs and keeps no other log, so a history is `Deriv.history` of a derivation, by definition.
- `AdaptonLean/History.lean`: events, node versions and edges, with Fumola's identities (meta-times, node ids, edge
  ids from 1001). It also writes Fumola's `IntoJSON` shape, character for character as adapton-ml writes it.
- `AdaptonLean/Tests.lean`: Fumola's pinned histories as theorems, checked by the kernel (`decide +kernel`, with no
  compiled-code axiom). They come from `crates/fumola/tests/test_adapton_graphical.rs` and the poke tests adapton-rs
  and adapton-ml share.

## Storage, and runs of real size

The engine is written once, against a small storage interface (`Store`). It has two instances:

- `ListGraph`, association lists: the specification, which the kernel can evaluate. The theorems use it.
- `TreeGraph`, balanced trees with an index of each node's readers: for real runs.

On every program tried, both give the same history (`adapton-lean stress N EDITS tree-same` checks it).

A feasibility probe, `AdaptonLean/Stress.lean`, builds a chain of N thunks over N cells, then pokes cells and repairs
the chain. Times are the compiled executable on 2 cores, with `TreeGraph`:

| N × edits | events | derivation items | run | history from the derivation | JSON | memory |
|---|---|---|---|---|---|---|
| 3,000 × 20 | 32k | 191k | 0.24 s | 13 ms | 0.16 s (7.5 MB) | 85 MB |
| 1,000 × 200 | 311k | 1.1M | 0.60 s | 0.10 s | | 173 MB |
| 10,000 × 20 | 95k | 597k | 2.2 s | 35 ms | | 128 MB |

The standard's run is 21.5k events. The derivation runs about 6 items per event. The last row grows faster than its
size because the chain is 10,000 forces deep, and each force checks the stack for itself. Merge sort's stack is
logarithmic.

## Running it

```
lake build                                              # also checks the theorems
lake exe adapton-lean history test_poke_signals_repair  # the history, as JSON
lake exe adapton-lean derivation test_poke_signals_repair
```

The derivation prints as an outline:

```
Poke-new 7
  · 6 "type": "pokeNode", "nodeId": ["7","Now","6"]
  Signal 7
    · 6 "type": "signalingBegin", "nodeId": ["7","Now","6"]
    · 6 "type": "edgeSignaled", "edgeId": "1004"
    ...
Force-repair 8
  · 7 "type": "forceBegin", "edgeId": "1005", "cacheHit": 5
  · 7 "type": "repairBegin", "nodeId": ["8","Now","2"]
  Repair-reevaluated 8
    ...
```

## Agreement so far

For the four pinned programs, this evaluator's histories agree item for item with adapton-ml's, under
adapton-consensus's comparator: events, nodes, edges and edge statuses. adapton-ml in turn agrees with the standard.
The standard's merge sort experiment needs functions, recursion and lists in the calculus first; see [PLAN.md](PLAN.md).

[consensus]: https://github.com/Adapton/adapton-consensus
