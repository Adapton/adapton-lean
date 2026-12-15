# The mergesort-tree experiment's example

The program is [`AdaptonLean/Experiments/ListTree.lean`](../../AdaptonLean/Experiments/ListTree.lean) in mode
`sort-tree`: adapton-consensus's merge sort on the list-tree incremental isomorphism (proposed,
Adapton/adapton-consensus#10) on 300 elements at K = 2, then 24 edits; the list is read once, to build the tree (the treeFromList preparation step), and the edits go to the tree itself (`treeRemove`, `treeReplace`, descending from its root). From the repository's root, after
`lake build`, this command made both files:

```
lake exe adapton-lean listtree history mergesort-tree sort-tree 300 2 10 0:remove,107:753,19:244,9:824,76:remove,190:346,240:remove,145:remove,179:878,107:remove,164:947,266:remove,237:remove,256:578,188:remove,165:remove,236:remove,34:remove,10:546,91:remove,9:506,80:remove,53:remove,212:479 history.json examples/mergesort-tree/derivation-engine.txt > examples/mergesort-tree/outputs.txt
```

- `outputs.txt`: the program's 25 outputs, one `OUT` line after the first run and after each edit's repair: the output
  tree's values, in order, read with `peek` (the sort of the list as edited so far).
- `derivation-engine.txt`: the graphical part of the run's derivation (`Deriv.engineOutlineOnto`, in
  `AdaptonLean/Core/Deriv.lean`): the put, poke, signal, force, repair and evaluate rule instances with their events,
  and the 50 timed spans (`Span`), each ending with its `timeEnd` event and the counts within it; the expression rules
  between them flattened.

`history.json`, the history itself, is not kept here; adapton-consensus keeps the standard's copy,
`standard/mergesort-tree.json`.
