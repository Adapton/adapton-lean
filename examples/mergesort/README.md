# The merge sort experiment's example

The program is [`AdaptonLean/Experiments/MergeSort.lean`](../../AdaptonLean/Experiments/MergeSort.lean),
adapton-consensus's standard experiment. From the repository's root, after `lake build`, this command made both files:

```
lake exe adapton-lean mergesort mergesort 300 3 3 10 190,162,203,106,50,175,24,12,86,209,45,131,174,183,142,68,259,6,296,245 history.json examples/mergesort/derivation-engine.txt > examples/mergesort/outputs.txt
```

- `outputs.txt`: the program's 21 outputs, one `OUT` line per force of the sorted output (before the removals, then
  after each).
- `derivation-engine.txt`: the graphical part of the run's derivation (`Deriv.engineOutlineOnto`, in
  `AdaptonLean/Core/Deriv.lean`): the put, poke, signal, force, repair and evaluate rule instances with their events, the
  expression rules between them flattened.

`history.json`, the history itself (8.9 MB), is not kept here; adapton-consensus keeps the standard's copy,
`standard/mergesort.json`.
