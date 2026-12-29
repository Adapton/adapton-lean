# adapton-lean

[Run the type checker and explore the experiment drivers](EXAMPLES.md)

Adapton's graphical semantics in Lean 4: a small language with Adapton's primitives, an evaluator that runs it over a
demanded computation graph (DCG), and the history it logs, in the shape [adapton-consensus][consensus] standardizes.
Every history comes from a derivation tree.

The executable semantics lets Lean participate in the same checks as the other ports.
The derivations also support proofs about individual runs.

## Binding views in the Core evaluator

[The binding-view experiment](https://github.com/Adapton/adapton-consensus/pull/60) follows a type change through a program of shadowing definitions. The Lean driver runs the recursive expression checker in the Core calculus. Each edit updates one revision and forces one root. Agreement covers answers, graph events, node versions, edges and span counters. Wall-clock performance is outside this check.

After building this checkout, run the [history replay](https://github.com/Adapton/adapton-consensus/blob/9c6610bb0e1de876ef4d776e1021910b018c7808/standard/release-v10.md) with the `--lean` flag pointing here.

## Install with Lake

Version 0.2.0 implements [Adapton standard v9](https://github.com/Adapton/adapton-consensus/tree/v9).
Use `leanprover/lean4:v4.36.0` in `lean-toolchain` and add this dependency to `lakefile.toml`.

```toml
[[require]]
name = "adapton-lean"
git = "https://github.com/Adapton/adapton-lean.git"
rev = "v0.2.0"
```

Run `lake update`. In a Lean file, import the Standing Demand module.

```lean
import AdaptonLean.Lib.Standing
#check Adapton.Standing.observe
#check Adapton.Standing.stabilize
```

Within `Adapton.Standing.run`, create a group with `group` and register roots
with `observe`. After editing inputs, `stabilize` demands live roots in
registration order. Use `value` to read a registration and `release` to
retire it. Reading a released registration returns `none`.

## How to read this code

The Lean source is in `AdaptonLean/`, in four folders by role. `AdaptonLean.lean` imports every module in the order
below; each module's docstring says what it is, what to read before it, and what is in it, in order.

```
AdaptonLean/
  Core/          the semantics
    Syntax.lean      the calculus: Sym, Prim, Exp, Value
    Projection.lean  a part of a value, by a path (for projected gets and forces)
    Symbol.lean      a symbol's hash and level (SipHash-1-3, as the other implementations)
    Graph.lean       the DCG's nodes and edges; the Store interface, ListGraph and TreeGraph
    History.lean     the history: events, node and edge records, ids, and its JSON
    Deriv.lean       derivations as data, and the history read off one
    Engine.lean      the evaluator: put, signal, force, repair, evaluate; it builds the derivation
    Notation.lean    Lean helpers for writing calculus programs
  Lib/           calculus programs the experiments share
    Lists.lean       pure list functions
    HashTrie.lean    hash tries, with lookups by projected gets
    Loop.lean        loops as level trees of thunks
  Experiments/   programs in the calculus
    MergeSort.lean   adapton-consensus's merge sort
    Typecheck.lean   adapton-consensus's typecheck
    ListTree.lean    adapton-consensus's list-tree experiments (listtree-list, listtree-tree), and the merge sort
                     on the list tree (mergesort-tree, mergesort-list)
    Stress.lean      a timing probe
  Tests/
    Kernel.lean      theorems: pinned histories, checked by the kernel when `lake build` builds them
    Compiled.lean    tests run compiled, by `adapton-lean test`
Main.lean        the executable's commands
examples/        what the executable writes for each experiment, and the command that made it
```

**Reading order.** For the semantics:

1. `Core/Syntax.lean`: the four types. `Exp` is the language; Adapton's primitives (`put`, `get`, `force`, `thunk`,
   `poke`, `within`, the projected `getAt`, `forceAt`, and `timed`, a timed span) are among its constructors.
2. `Core/Graph.lean`: what the graph holds while a program runs: `Node` (a cell, or a thunk with its cached result and
   trace) and `Edge` (a get, force or allocation, and whether it is signaled), and the `Store` interface they are kept
   behind.
3. `Core/History.lean`, then `Core/Deriv.lean`: what a run produces. A `Deriv` is a tree of rule instances (`Rule`),
   each with its body, the history entries (`Entry`) its own step logs interleaved with its premises' derivations; the
   history is `Deriv.history`, the entries read in order.
4. `Core/Engine.lean`: the evaluator, in the monad `M` over one `State`. `withRule` opens a rule instance around each
   step; `putNode` and `signal` handle a change; the mutual block `eval`, `forceNamed`, `repair`, `walk`, `evaluate` is
   the rest; `run` runs a program from the empty graph. The state keeps no log besides the derivation, so
   `State.history` is `Deriv.history` of `State.deriv`, by definition.
5. `Tests/Kernel.lean`: the smallest whole programs, with the events they must log, as theorems.

`Core/Projection.lean` and `Core/Symbol.lean` can wait until a projected get or a symbol's level comes up.

For the experiments: `Core/Notation.lean` (how a calculus program is written in Lean here: named functions bound by
`lets`, then a body), then `Experiments/MergeSort.lean`; for typecheck, `Lib/Lists.lean`, `Lib/HashTrie.lean`,
`Lib/Loop.lean`, then `Experiments/Typecheck.lean`. `Main.lean` runs them.

**Where things live.**

| | |
|---|---|
| the calculus | `Exp`, `Value` in `Core/Syntax.lean` |
| the graphical semantics | `Core/Engine.lean`: `eval`, `putNode`, `signal`, `forceNamed`, `repair` (Algorithm 1), `evaluate` |
| the graph and its storage | `Node`, `Edge`, `Store`, `ListGraph` (the specification), `TreeGraph` (for real runs) in `Core/Graph.lean` |
| the derivation | `Rule`, `Deriv`, `Item`, `Entry` in `Core/Deriv.lean`; built by `withRule` and `logEntry` in `Core/Engine.lean` |
| the history | `History`, `Event`, `HNode`, `HEdge` in `Core/History.lean`; read off a derivation by `Deriv.history` |
| the history's JSON | `History.json` in `Core/History.lean` |
| timed spans and their counts | `Rule.span`, `Counts`, `Deriv.entriesOnto` in `Core/Deriv.lean`; `withSpan` in `Core/Engine.lean` |
| the theorems | `Tests/Kernel.lean` |

Two names to know: the `H` in `HNode`, `HEdge` and `HAction` is for "history" (they are the engine's `Node`, `Edge` and
`Action` as text, as a history records them); and `fuel`, everywhere in the evaluator and the projections, is a natural
every recursive call spends, so that every function is total and the kernel can evaluate it.

## What is here

- **The core calculus** (`Core/Syntax.lean`): Fumola's core with Adapton's primitives. A program can put a cell or a
  thunk under a name, get, force, poke, make a thunk (capturing only the variables its body names), and run inside a
  space; it can also get or force one part of a value (`Core/Projection.lean`).
- **The graphical semantics, runnable** (`Core/Engine.lean`): put, signal, force, repair (Algorithm 1) and evaluate,
  step for step as Fumola's graphical engine in history mode does them, and as adapton-rs and adapton-ml do them too.
  Recursion is on fuel, so every function is total, and running out of fuel is an error, never a wrong answer.
- **Derivations as data** (`Core/Deriv.lean`): a derivation is a tree of rule instances (`Put-new`, `Signal`,
  `Force-repair`, `Repair-reevaluated`, `Evaluate`, one rule per expression form, and so on). Each rule's body is the
  entries its own step logs, interleaved in order with its premises' derivations. The evaluator builds the derivation
  as it runs and keeps no other log, so a history is `Deriv.history` of a derivation, by definition.
- **Timed spans and their counts**: `timed l e` runs `e` as a `Span`
  rule instance whose premise is `e`'s derivation. The history reads its `timeBegin` and `timeEnd` events off the rule,
  at the meta-times it began and ended (a span takes none), and the `timeEnd` carries the span's counts: the instances
  of the graphical rules in its premise (`Counts` in `Core/Deriv.lean`), the same six adapton-ml counts. puts are
  `Put-new` and `Put-match`; gets `E-get` and `E-getAt`; forces `E-force` and `E-forceAt` (the program's own, not a
  repair's); misses `Force-miss`; re-evaluations `Repair-reevaluated`; reuses `Force-hit` and `Repair-aligned`.
- **The history** (`Core/History.lean`): events, node versions and edges, with Fumola's identities (meta-times, node
  ids, edge ids from 1001). It also writes Fumola's `IntoJSON` shape, character for character as adapton-ml writes it.
- **Symbols' levels** (`Core/Symbol.lean`): SipHash-1-3 over a symbol's printed form, as the other implementations
  compute it.
- **The experiments** (`Experiments/`, below), and the hash trie and loop the second needs (`Lib/`).
- **Theorems** (`Tests/Kernel.lean`): Fumola's pinned histories, checked by the kernel (`decide +kernel`, with no
  compiled-code axiom). They come from `crates/fumola/tests/test_adapton_graphical.rs` and the poke tests adapton-rs
  and adapton-ml share.

## Storage, and runs of real size

The engine is written once, against a small storage interface (`Store`). It has two instances:

- `ListGraph`, association lists: the specification, which the kernel can evaluate. The theorems use it.
- `TreeGraph`, balanced trees with an index of each node's readers: for real runs.

On every program tried, both give the same history (`adapton-lean stress N EDITS tree-same` checks it).

A feasibility probe, `AdaptonLean/Experiments/Stress.lean`, builds a chain of N thunks over N cells, then pokes cells and repairs
the chain. Times are the compiled executable on 2 cores, with `TreeGraph`:

| N × edits | events | derivation items | run | history from the derivation | JSON | memory |
|---|---|---|---|---|---|---|
| 3,000 × 20 | 32k | 191k | 0.24 s | 13 ms | 0.16 s (7.5 MB) | 85 MB |
| 1,000 × 200 | 311k | 1.1M | 0.60 s | 0.10 s | | 173 MB |
| 10,000 × 20 | 95k | 597k | 2.2 s | 35 ms | | 128 MB |

The example run is 21.5k events. The derivation runs about 6 items per event. The last row grows faster than its
size because the chain is 10,000 forces deep, and each force checks the stack for itself. Merge sort's stack is
logarithmic.

## Crossover plots

The published plots and samples below used the original history-recording evaluator.
The current probe runs both strategies in v8 timing mode. It omits the derivation,
direct counters and caller edges. Run both strategies again when comparing timings
under this mode. For the historical setup, use the [original probe](https://github.com/Adapton/adapton-lean/blob/cc168cfd5364d4043b3031268f83f8a57d720a2f/Crossover.lean).

How soon does reuse pay inside the evaluator? With 256 values and 16 edits,
the graph took **61.86 ms** against **181.22 ms** for fresh merge sorts.
In the published measurements both sides ran the same full-output merge under
`TreeGraph`, including construction of the derivation. The dashed line
recomputes every result. The solid line builds once and repairs after edits.

| 32 values | 64 values |
|---|---|
| ![32 values](bench/32.svg) | ![64 values](bench/64.svg) |
| **128 values** | **256 values** |
| ![128 values](bench/128.svg) | ![256 values](bench/256.svg) |

The crossover is the earliest sampled edit count at which the graph wins
and stays ahead through the final checkpoint. Times include the initial
demand and all 16 edits in the last two columns.

| Values | Crossover (edits) | Fresh (ms) | DCG (ms) |
|---:|---:|---:|---:|
| 32 | 2 | 13.23 | 7.31 |
| 64 | 1 | 26.91 | 14.75 |
| 128 | 1 | 65.85 | 28.86 |
| 256 | 1 | 181.22 | 61.86 |

<details>
<summary>Workload, samples and reproduction</summary>

[The probe](Crossover.lean) generates a balanced merge expression. The DCG
reads named cells and memoizes subtrees of eight or more elements. Edit i
pokes position (11 + 37i) modulo the size with a new minimum, 15 − i.
The fresh program receives each edited input as literals. Each checkpoint
starts a new evaluator run. Program generation, reference sorting, output
verification and history serialization are outside the timer. Every output
is checked against Lean’s `List.mergeSort` afterward.

The [samples](bench/samples.csv) record elapsed nanoseconds on a shared Linux
Xeon Platinum 8573C with Lean 4.36.0. Each point shows the median for seeds
11–15 after warm-up with seed 10. Checkpoint order rotates and strategy
order alternates. These measurements concern evaluator costs, separate
from native sorting and the consensus history checks.

```sh
lake build crossover
ulimit -s unlimited
.lake/build/bin/crossover > bench/samples.csv
python3 bench/plot.py
```

</details>

## Running it

```
lake build                                              # also checks the theorems
lake exe adapton-lean test                              # the tests run compiled
lake exe adapton-lean history test_poke_signals_repair  # the history, as JSON
lake exe adapton-lean derivation test_poke_signals_repair
lake exe adapton-lean derivation-engine test_poke_signals_repair  # its graphical part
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

The small programs are `AdaptonLean/Tests/Kernel.lean`'s: `test_events`, `test_poke_events`, `test_poke_signals`,
`test_poke_signals_repair`, `sum_doubles` and `test_timed`. The runs below need a big stack (`ulimit -s unlimited`).

## The experiments

CI uses [`consensus-ref`](consensus-ref) to select the [adapton-consensus](https://github.com/Adapton/adapton-consensus) checkout.
Run the shared experiments with that checkout to reproduce the check. The checker compares
outputs with fresh computations and normalized DCG histories with the standard.
Timing and crossover points are measured separately.

This port is a **Core** member. Propose changes to the expected history in adapton-consensus.
Adoption requires every Core implementation to reproduce the proposal.
See the [adoption process](https://github.com/Adapton/adapton-consensus/blob/main/WORKFLOW.md) and [member status](https://github.com/Adapton/adapton-consensus/blob/main/members.json).

The examples include `mergesort` and `typecheck`. Each experiment's folder in
`examples/` holds its outputs and the graphical part of its derivation, with a README naming the command that made
them.

### Merge sort

`AdaptonLean/Experiments/MergeSort.lean` is adapton-consensus's merge sort, written in the calculus. It follows Fumola's program as
adapton-ml ports it, with the same cell and thunk names and the same effects in the same order. Chunks are lists, and a
merge accumulates cons cells and reverses them. Every memoized call is `f(arg)`, a thunk that names just the function
and its argument.

```
lake exe adapton-lean mergesort mergesort 300 3 3 10 190,162,203,... history.json [derivation.txt]
```

The example records 21,536 events, 2,772 nodes, 10,957 edges and 21 outputs.
Its derivation has 4.1 million rule instances, most of them expression rules (1.6 million `E-var`).
`examples/mergesort/derivation-engine.txt` is the graphical part: the 6,479 put, poke, signal, force, repair and
evaluate instances with their events, nested up to 36 deep, and the expression rules between them flattened.

### Type checking

The `typecheck` experiment keeps the statics of a toy program of top-level
definitions up to date across edits to one definition at a time. It needs three things the merge sort does not, each
ported from adapton-ml (Adapton/adapton-ml#3) effect for effect:

- **Projected gets** (and forces), in the calculus and the engine: `getAt p proj` is `E[get p]` for the projection
  `proj`, a value: a path of steps (`0` the first of a pair, `1` the second, `(2, k)` the value under the key `k` in a
  list of pairs, `(3, [p, q])` several at once). The edge records the projection and the part it saw; signaling
  re-applies the projection to the new value and marks the edge only if that part changed, and a repair compares the
  projected parts. A history writes an edge's projection only when it has one. The functions stay total: projections
  recurse on fuel (`Value.project`, in `AdaptonLean/Core/Projection.lean`), and the empty path, every other edge's, is
  answered at once, so the kernel still evaluates the theorems.
- **A hash trie** (`AdaptonLean/Lib/HashTrie.lean`): nodes are cells named by version and path, each keeping its
  subtree's size first; the empty map is built whole to a fixed depth; lookups are projected gets.
- **A loop** (`AdaptonLean/Lib/Loop.lean`): a level tree of thunks over the steps, chunked at whole level K, each step
  putting its value in a destination cell.

`AdaptonLean/Experiments/Typecheck.lean` is the experiment, as [the OCaml checker](https://github.com/Adapton/adapton-ml/blob/main/experiments/typecheck.ml) runs it:

```
lake exe adapton-lean typecheck history typecheck small 8 0 0:same,0:new,0:orig,4:new,4:orig,7:same,7:new history.json [derivation.txt]
```

The example derivation has 102,286 rule instances. The checker compares its history
with `standard/typecheck.json` and checks each output against a fresh computation.

### The list-tree isomorphism

The standard includes `listtree-list` and `listtree-tree`
(adapton-ml's `List_tree`, the merge sort's treeFromList preparation step), and timed spans with their counts.
`AdaptonLean/Experiments/ListTree.lean` is the program, as [the OCaml driver](https://github.com/Adapton/adapton-ml/blob/main/experiments/listtree.ml) runs it:
a list of named cells becomes a chunked level tree by a DCG, reduceUp makes the tree a chunk stream (each node
appending its left stream to its right one, lazily), and the stream becomes the merge sort's output tree; then 24
edits, to the list (`list`) or to the tree itself (`tree`), each in a span `edit`, each followed by a span `repair`.
The driver's bookkeeping stays outside the semantics: the cell before each edited element is worked out in Lean before
the program runs, and positions by symbol are a table given to the program, read by a pure function.

```
lake exe adapton-lean listtree history listtree-list list 300 2 10 0:remove,107:753,... history.json [derivation.txt]
```

| | events | nodes | edges | rule instances | graphical ones |
|---|---|---|---|---|---|
| `listtree-list` | 21,008 | 3,406 | 9,372 | 670,723 | 8,207 |
| `listtree-tree` | 18,810 | 3,307 | 8,733 | 1,013,446 | 7,471 |

The checker compares histories, span boundaries and operation counts with `standard/listtree-*.json`.
The tree input uses more expression rules for position lookups because it scans the table.

### The merge sort on the list tree

The standard includes `mergesort-tree` and `mergesort-list`:
the same treeFromList preparation step, then a sort of the same shape as the tree-to-stream reduction, with a merge
where the append was (adapton-ml's `List_tree.sorted_stream`). `ListTree.lean`'s `sortTreeFns` is the port: reduceUp
over the input tree with an environment (K and the order) inside each node's memo argument (`reduceEnv`, each node a
thunk named by its symbol, the left side first); each leaf's chunk sorted by the thunk `chunkSort(head)`
(MergeSort.lean's `leafSort`); each node's sides merged lazily within the space `cmerge(symbol)` (MergeSort.lean's
`cmb`), the merged stream re-cut into chunks at whole level K; the sorted stream becomes the output tree. The same 24
edits, to the tree (`sort-tree`) or to the list (`sort-list`), in the same spans.

```
lake exe adapton-lean listtree history mergesort-tree sort-tree 300 2 10 0:remove,107:753,... history.json [derivation.txt]
```

| | events | nodes | edges | rule instances | graphical ones |
|---|---|---|---|---|---|
| `mergesort-tree` | 33,624 | 6,330 | 14,144 | 3,200,300 | 14,145 |
| `mergesort-list` | 35,831 | 6,429 | 14,782 | 2,857,587 | 14,891 |

The checker compares both histories with their corresponding files in `standard/`,
including span boundaries and counts. Each output must equal a fresh sort of the edited list.

`examples/typecheck/derivation-engine.txt` is the graphical part: the 620 put, poke, signal, force, repair and evaluate
instances with their events, nested up to 20 deep. `lake exe adapton-lean test` runs the tests of the trie, the loop and
the experiment's outputs (ported from adapton-ml's, in `AdaptonLean/Tests/Compiled.lean`); they hash symbols, so they
run compiled rather than as theorems.

For four smaller programs (Fumola's pinned tests), the histories also agree with adapton-ml's item for item, edge
statuses included.

[consensus]: https://github.com/Adapton/adapton-consensus

## Immediate thunk demands

Timing and performance runs recognize the literal expression used by
`memo`, a force whose operand puts a thunk. Within a running parent the
two obligations share a trace position and reader entry. The allocation
is checked before and after child repair, including the naming space.
An equal result from a different body does not validate the old allocation.
Projected forces, separate handles and top-level observations keep their
existing behavior. History uses the original evaluator path, with separate
put and force actions, events and checkpoints. No change to standard v8.

Run `lake build` to check the three modes, warm-cache observation, body
replacement and active-name conflict in `AdaptonLean/Tests/CountsV8.lean`.
This is a representation experiment. It does not establish a Lean speedup.
