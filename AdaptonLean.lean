-- Adapton's graphical semantics in Lean 4. README.md's "How to read this code" gives the order to read these in.

-- Core: the calculus, the graph, the evaluator, derivations and histories.
import AdaptonLean.Core.Syntax
import AdaptonLean.Core.Projection
import AdaptonLean.Core.Symbol
import AdaptonLean.Core.Graph
import AdaptonLean.Core.History
import AdaptonLean.Core.Deriv
import AdaptonLean.Core.Engine
import AdaptonLean.Core.Notation

-- Lib: calculus programs the experiments share.
import AdaptonLean.Lib.Lists
import AdaptonLean.Lib.HashTrie
import AdaptonLean.Lib.Loop
import AdaptonLean.Lib.Standing

-- Experiments: adapton-consensus's, and a timing probe.
import AdaptonLean.Experiments.MergeSort
import AdaptonLean.Experiments.Typecheck
import AdaptonLean.Experiments.ListTree
import AdaptonLean.Experiments.Stress

-- Tests: theorems the kernel checks (by `lake build`), and tests run compiled (by `adapton-lean test`).
import AdaptonLean.Tests.Kernel
import AdaptonLean.Tests.Compiled
import AdaptonLean.Tests.CountsV8
