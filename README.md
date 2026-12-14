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
- `AdaptonLean/Symbol.lean`: a symbol's level, SipHash-1-3 over its printed form, as the other implementations compute
  it.
- `AdaptonLean/HashTrie.lean`, `AdaptonLean/Loop.lean`, `AdaptonLean/Typecheck.lean`: the second experiment (below).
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

## The standard experiment

`AdaptonLean/MergeSort.lean` is adapton-consensus's merge sort, written in the calculus. It follows Fumola's program as
adapton-ml ports it, with the same cell and thunk names and the same effects in the same order. Chunks are lists, and a
merge accumulates cons cells and reverses them. Every memoized call is `f(arg)`, a thunk that names just the function
and its argument.

```
lake exe adapton-lean mergesort mergesort 300 3 3 10 190,162,203,... history.json [derivation.txt]
```

Its history agrees with `standard/mergesort.json` item for item: 21,536 events, 2,772 nodes and 10,957 edges, with all
21 outputs right. Its derivation has 4.1 million rule instances, most of them expression rules (1.6 million `E-var`).
`examples/mergesort/derivation-engine.txt` is the graphical part: the 6,479 put, poke, signal, force, repair and
evaluate instances with their events, nested up to 36 deep, and the expression rules between them flattened.

## The second experiment: type checking (proposed)

adapton-consensus's `typecheck` experiment (proposed in Adapton/adapton-consensus#2, WORKFLOW.md's situation 2) keeps
the statics of a toy program of top-level definitions up to date across edits to one definition at a time. It needs
three things the merge sort does not, each ported from adapton-ml (Adapton/adapton-ml#3) effect for effect:

- **Projected gets** (and forces), in the calculus and the engine: `getAt p proj` is `E[get p]` for the projection
  `proj`, a value: a path of steps (`0` the first of a pair, `1` the second, `(2, k)` the value under the key `k` in a
  list of pairs, `(3, [p, q])` several at once). The edge records the projection and the part it saw; signaling
  re-applies the projection to the new value and marks the edge only if that part changed, and a repair compares the
  projected parts. A history writes an edge's projection only when it has one. The functions stay total: projections
  recurse on fuel (`Value.project`), and the empty path, every other edge's, is answered at once, so the kernel still
  evaluates the theorems.
- **A hash trie** (`AdaptonLean/HashTrie.lean`): nodes are cells named by version and path, each keeping its subtree's
  size first; the empty map is built whole to a fixed depth; lookups are projected gets.
- **A loop** (`AdaptonLean/Loop.lean`): a level tree of thunks over the steps, chunked at whole level K, each step
  putting its value in a destination cell.

`AdaptonLean/Typecheck.lean` is the experiment, as adapton-consensus's OCaml driver runs it:

```
lake exe adapton-lean typecheck history typecheck small 8 0 0:same,0:new,0:orig,4:new,4:orig,7:same,7:new history.json
```

Its history agrees with the proposed `standard/typecheck.json` item for item (2,439 events, 290 nodes, 1,582 edges),
and with adapton-ml's, statuses included, with all 8 outputs right. `lake exe adapton-lean test` runs the tests of the
trie, the loop and the experiment's outputs (ported from adapton-ml's); they hash symbols, so they run compiled rather
than as theorems.

For four smaller programs (Fumola's pinned tests), the histories also agree with adapton-ml's item for item, edge
statuses included.

[consensus]: https://github.com/Adapton/adapton-consensus
