# The typecheck experiment's example

The program is [`AdaptonLean/Experiments/Typecheck.lean`](../../AdaptonLean/Experiments/Typecheck.lean),
adapton-consensus's second experiment (standard version 2), built on the hash trie and the loop in
[`AdaptonLean/Lib/`](../../AdaptonLean/Lib). From the repository's root, after `lake build`, this command made both
files:

```
lake exe adapton-lean typecheck history typecheck small 8 0 0:same,0:new,0:orig,4:new,4:orig,7:same,7:new history.json examples/typecheck/derivation-engine.txt > examples/typecheck/outputs.txt
```

- `outputs.txt`: the program's 8 outputs, one `OUT` line after the first check and after each of the 7 edits: for each
  of the 16 definitions, its type's code times 100 plus its errors (an edit `i:new` makes `a_i` a Float, so `a_i`
  reads 100 and `b_i`, which adds it, has one error).
- `derivation-engine.txt`: the graphical part of the run's derivation (`Deriv.engineOutlineOnto`, in
  `AdaptonLean/Core/Deriv.lean`): the put, poke, signal, force, repair and evaluate rule instances with their events, the
  expression rules between them flattened.

`history.json`, the history itself, is not kept here; adapton-consensus keeps the standard's copy,
`standard/typecheck.json`.
