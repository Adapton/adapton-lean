/-
adapton-consensus's list-tree experiments, `listtree-list` and `listtree-tree`, in the core calculus: the list-tree
incremental isomorphism (adapton-ml's src/list_tree.ml), the merge sort's treeFromList preparation step; and the merge
sort on the list tree, `mergesort-tree` and `mergesort-list`. It follows adapton-consensus's drivers/ocaml/listtree.ml
effect for effect, with the same names for every cell and thunk.

- **list to tree** (`fromList`): the list cut into chunks before each element of whole level K or above; a leaf
  `head-leaf` per chunk; a node `head-binary` per later chunk; the thunks `head-rec1` and `head-rec2`;
- **tree to stream** (`stream`): reduceUp over the input tree, each leaf one cell of a chunk stream, each node its left
  stream lazily appended to its right one within the space `append(symbol)`, the rest after each chunk a thunk named by
  the chunk;
- **stream to tree**: the merge sort's own output tree (MergeSort.lean's `chunkStreamTree`);
- **the merge sort** (`sortedStream`, the modes `sort-tree` and `sort-list`): the same treeFromList preparation step,
  then the same shape as tree to stream with a merge where the append was: reduceUp over the input tree, each leaf's
  chunk sorted by the thunk `chunkSort(head)` (MergeSort.lean's `leafSort`), each node its sides' sorted streams merged
  lazily within the space `cmerge(symbol)` (MergeSort.lean's `cmb`), the merged stream re-cut into chunks at whole
  level K;
- **edits**: in `list` mode, to the input list (the cell before the element put); in `tree` mode, to the tree itself
  (`treeRemove`, `treeReplace`), descending from the root by comparing positions.

The driver's bookkeeping stays outside the semantics, as in the OCaml driver: the cell before each edited element (its
`prev`) is worked out here, in Lean, before the program runs, and the positions by symbol are a table the program is
given (`posTab`), read by a pure function. The outputs are the output tree's values after the first run and after each
repair, read with `peek` (no edge, no meta-time): a correctness check outside the semantics.

Records and variants, as MergeSort.lean's:
- a list cell: (element, symbol, next cell); a chunk: a list of (symbol, element);
- a stream cell: (chunk of (element, symbol), name, next thunk);
- a level tree: (0, ()) empty, (1, (symbol, chunk)) a leaf, (2, (symbol, level, left, right)) a node.

Where OCaml's order of evaluation orders two effects (`join`'s `match (get l, get r)`: l first, as the standard shows),
the lets here follow it.
-/
import AdaptonLean.Experiments.MergeSort

namespace Adapton.ListTree
open Exp Adapton.Notation Adapton.MergeSort

/-- the parts of a node's record `(symbol, level, left, right)` -/
def bSym (b : Exp) : Exp := tupAt b 0 4
def bLevel (b : Exp) : Exp := tupAt b 1 4
def bLeft (b : Exp) : Exp := tupAt b 2 4
def bRight (b : Exp) : Exp := tupAt b 3 4
def isTag (nd : Exp) (k : Nat) : Exp := eq (fst nd) (n k)

/-- MergeSort.lean's functions this program shares: the input list, and the output tree. -/
def shared : List (String × Exp) :=
  (inputFns ++ outputFns).filter fun (x, _) => ["gen", "ofArray", "outLeaf", "ctr", "chunkStreamTree"].contains x

/-- MergeSort.lean's functions the merge sort on the list tree shares besides: a leaf's sort, and the lazy merge. -/
def sortShared : List (String × Exp) :=
  sortFns.filter fun (x, _) => ["leafSort", "cmb"].contains x

/-- The merge sort on the list tree (List_tree.sorted_stream and the driver's thunk bodies): tree to sorted stream to
tree. An environment `env` is `(k, le)`, passed inside each node's memo argument. -/
def sortTreeFns : List (String × Exp) :=
  [ -- (List_tree.sort_leaf: Level_tree.leaf_sorted_by, the thunk chunkSort(head), its end the thunk (nilChunks))
    ("sortLeaf", fn ["env", "head", "chunk"]
        (memo (symCall (txt "chunkSort") (v "head")) "leafSort" (tup [v "head", v "chunk", pointer (txt "(nilChunks)"), snd (v "env")]))),
    -- (List_tree.sort_binary: Level_tree.chunk_merge_by on the sides' streams, within the space cmerge(symbol))
    ("sortBinary", fn ["env", "s", "xs", "ys"] (within (symCall (txt "cmerge") (v "s"))
        (ap (v "cmb") [tup [v "xs", n 0, v "ys", n 0, fst (v "env"), pointer (txt "(nilChunks)"), snd (v "env")]]))),
    -- (List_tree.reduce_env, or, flagged, its reduce_env_gap: each node a thunk named by its symbol, holding the node
    -- and the environment; the left side first)
    ("reduceEnv", rfn "reduceEnv" ["a"] (destr ["t", "env"] (snd (v "a")) (ite (fst (v "a"))
        (lets [("b", snd (v "t")),
               ("l", ap (v "reduceEnv") [pair (bool false) (pair (get (bLeft (v "b"))) (v "env"))]),
               ("r", ap (v "reduceEnv") [pair (bool false) (pair (get (bRight (v "b"))) (v "env"))])]
          (ap (v "sortBinary") [v "env", bSym (v "b"), v "l", v "r"]))
        (ite (isTag (v "t") 0) none
          (ite (isTag (v "t") 1) (ap (v "sortLeaf") [v "env", fst (snd (v "t")), snd (snd (v "t"))])
            (memo (bSym (snd (v "t"))) "reduceEnv" (pair (bool true) (pair (v "t") (v "env"))))))))),
    ("sortedStream", fn ["k", "le", "t"] (caseOpt (v "t") none "r"
        (ap (v "reduceEnv") [pair (bool false) (pair (get (v "r")) (pair (v "k") (v "le")))]))),
    -- (the thunk OutTree's body, its argument (k, le, InTree) in sort-list mode or (k, le, treeRoot) in sort-tree mode.
    -- The OCaml driver's `nat_le` is a constant of its thunk's function; here it rides in the argument, the same
    -- value at every put)
    ("sortBodyList", fn ["a"] (destr ["k", "le", "t"] (v "a")
        (within (txt "outputTree") (ap (v "chunkStreamTree") [ap (v "sortedStream") [v "k", v "le", force (v "t")]])))),
    ("sortBodyTree", fn ["a"] (destr ["k", "le", "root"] (v "a")
        (within (txt "outputTree") (ap (v "chunkStreamTree") [ap (v "sortedStream") [v "k", v "le", get (v "root")]])))) ]

/-- List to tree, tree to stream, stream to tree. -/
def fns : List (String × Exp) :=
  [ -- (List_tree.read_chunk: the chunk beginning with the cell `c`, read one cell at a time up to the next boundary,
    -- that cell read too; and the cell after the chunk)
    ("readGo", rfn "readGo" ["k", "nxt", "acc"] (lets [("d", get (v "nxt"))]
        (caseOpt (v "d") (pair (v "acc") (v "nxt")) "dc"
          (ite (chunkBoundary (symOfCell (v "dc")) (v "k")) (pair (v "acc") (v "nxt"))
            (ap (v "readGo") [v "k", nextOf (v "dc"), cons (pair (symOfCell (v "dc")) (elemOf (v "dc"))) (v "acc")]))))),
    ("readChunk", fn ["k", "c"] (lets
        [("r", ap (v "readGo") [v "k", nextOf (v "c"), cons (pair (symOfCell (v "c")) (elemOf (v "c"))) nil])]
        (pair (ap (v "revOnto") [fst (v "r"), nil]) (snd (v "r"))))),
    -- (List_tree.from_list_rec: Level_tree.from_list_rec, a chunk where it took an element)
    ("fromListRec", rfn "fromListRec" ["a"] (destr ["k", "list", "left", "parent", "nil"] (v "a")
        (lets [("lc", get (v "list"))]
          (caseOpt (v "lc") (pair (v "left") (v "nil")) "c"
            (lets [("s", symOfCell (v "c")), ("level", symLevel (v "s"))]
              (ite (levelLte (v "level") (v "parent"))
                (destr ["chunk", "rest"] (ap (v "readChunk") [v "k", v "c"])
                  (lets [("rl", put (symTag (v "s") (txt "leaf")) (tElem (v "s") (v "chunk"))),
                         ("r", memo (symTag (v "s") (txt "rec1")) "fromListRec"
                            (tup [v "k", v "rest", v "rl", some (v "level"), v "nil"])),
                         ("left2", put (symTag (v "s") (txt "binary")) (tBin (v "s") (v "level") (v "left") (fst (v "r"))))]
                    (memo (symTag (v "s") (txt "rec2")) "fromListRec" (tup [v "k", snd (v "r"), v "left2", v "parent", v "nil"]))))
                (pair (v "left") (v "list")))))))),
    ("fromList", fn ["k", "head"] (lets [("hc", get (v "head"))]
        (caseOpt (v "hc") none "c"
          (lets [("nil", put (txt "(nilList)") none),
                 ("cr", ap (v "readChunk") [v "k", v "c"]),
                 ("leaf", put (symTag (symOfCell (v "c")) (txt "leaf")) (tElem (symOfCell (v "c")) (fst (v "cr"))))]
            (some (fst (ap (v "fromListRec") [tup [v "k", snd (v "cr"), v "leaf", none, v "nil"]]))))))),
    -- (the thunk InTree's body, (k, head))
    ("inTree", fn ["a"] (within (txt "inputTree") (ap (v "fromList") [fst (v "a"), snd (v "a")]))),
    -- (List_tree.stream_leaf: a leaf's chunk as one stream cell, its end the thunk (nilChunks))
    ("streamLeaf", fn ["head", "chunk"] (some (tup [ap (v "swapAll") [v "chunk"], v "head", pointer (txt "(nilChunks)")]))),
    -- (List_tree.append, or, flagged, append_rest: each cell of xs again, its rest a thunk named by its chunk's name)
    ("app2", rfn "app2" ["a"] (ite (fst (v "a"))
        (destr ["c", "ys"] (snd (v "a")) (ap (v "app2") [pair (bool false) (pair (force (nextOf (v "c"))) (v "ys"))]))
        (destr ["xs", "ys"] (snd (v "a"))
          (caseOpt (v "xs") (v "ys") "c"
            (some (tup [chunkOf (v "c"), nameOf (v "c"), thunkPut (nameOf (v "c")) "app2" (pair (bool true) (pair (v "c") (v "ys")))])))))),
    ("streamBinary", fn ["s", "xs", "ys"] (within (symCall (txt "append") (v "s")) (ap (v "app2") [pair (bool false) (pair (v "xs") (v "ys"))]))),
    -- (Level_tree.reduce_up with List_tree's leaf and node functions, or, flagged, its reduce_up_gap: each node a thunk
    -- named by its symbol, holding the node; the left side first)
    ("reduceUp", rfn "reduceUp" ["a"] (ite (fst (v "a"))
        (lets [("b", snd (snd (v "a"))),
               ("l", ap (v "reduceUp") [pair (bool false) (get (bLeft (v "b")))]),
               ("r", ap (v "reduceUp") [pair (bool false) (get (bRight (v "b")))])]
          (ap (v "streamBinary") [bSym (v "b"), v "l", v "r"]))
        (lets [("t", snd (v "a"))]
          (ite (isTag (v "t") 0) none
            (ite (isTag (v "t") 1) (ap (v "streamLeaf") [fst (snd (v "t")), snd (snd (v "t"))])
              (memo (bSym (snd (v "t"))) "reduceUp" (pair (bool true) (v "t")))))))),
    ("stream", fn ["t"] (caseOpt (v "t") none "r" (ap (v "reduceUp") [pair (bool false) (get (v "r"))]))),
    -- (the thunk OutTree's body: list mode given InTree, tree mode the cell treeRoot)
    ("outBodyList", fn ["t"] (within (txt "outputTree") (ap (v "chunkStreamTree") [ap (v "stream") [force (v "t")]]))),
    ("outBodyTree", fn ["root"] (within (txt "outputTree") (ap (v "chunkStreamTree") [ap (v "stream") [get (v "root")]]))),
    -- (List_tree.peek_out_vals: the output tree's values in order, read with peek)
    ("peekWalk", rfn "peekWalk" ["t"] (lets [("nd", peek (v "t") unit)]
        (ite (isTag (v "nd") 1) (ap (v "firsts") [snd (snd (v "nd"))])
          (ite (isTag (v "nd") 2)
            (lets [("l", ap (v "peekWalk") [bLeft (snd (v "nd"))]), ("r", ap (v "peekWalk") [bRight (snd (v "nd"))])]
              (ap (v "append") [v "l", v "r"]))
            nil)))),
    ("peekVals", fn ["t"] (caseOpt (v "t") nil "r" (ap (v "peekWalk") [v "r"]))) ]

/-- The tree's edits (List_tree.remove and replace), at the top level. `tab` is the driver's positions by symbol. -/
def editFns : List (String × Exp) :=
  [ ("posOf", rfn "posOf" ["tab", "s"] (caseList (v "tab") (n 0) "h" "t"
        (ite (eq (fst (v "h")) (v "s")) (snd (v "h")) (ap (v "posOf") [v "t", v "s"])))),
    ("replaceSym", rfn "replaceSym" ["l", "s", "x"] (caseList (v "l") nil "h" "t"
        (cons (ite (eq (fst (v "h")) (v "s")) (pair (v "s") (v "x")) (v "h")) (ap (v "replaceSym") [v "t", v "s", v "x"])))),
    -- (put `sub` where the last step of `path` led, or in `root`; a step is (cell, node, went left))
    ("replaceChild", fn ["root", "path", "sub"] (caseList (v "path") (put (v "root") (v "sub")) "st" "_up"
        (destr ["at", "node", "wl"] (v "st")
          (lets [("b", snd (v "node"))]
            (put (v "at") (ite (v "wl")
              (tBin (bSym (v "b")) (bLevel (v "b")) (oget (v "sub")) (bRight (v "b")))
              (tBin (bSym (v "b")) (bLevel (v "b")) (bLeft (v "b")) (oget (v "sub"))))))))),
    -- (the two sides joined, `tail` appended to the last chunk of `l`; `match (get l, get r)` gets l first)
    ("join", rfn "join" ["l", "r", "tail"] (lets [("ln", get (v "l")), ("rn", get (v "r"))]
        (ite (and_ (isTag (v "ln") 1) (isTag (v "rn") 1))
          (lets [("_", put (v "l") (tElem (fst (snd (v "ln"))) (ap (v "append") [snd (snd (v "ln")), v "tail"])))] (v "l"))
          (ite (and_ (isTag (v "ln") 2) (or_ (not_ (isTag (v "rn") 2)) (le (bLevel (snd (v "rn"))) (bLevel (snd (v "ln"))))))
            (lets [("x", snd (v "ln")),
                   ("right", ap (v "join") [bRight (v "x"), v "r", v "tail"]),
                   ("_", put (v "l") (tBin (bSym (v "x")) (bLevel (v "x")) (bLeft (v "x")) (v "right")))]
              (v "l"))
            (lets [("y", snd (v "rn")),
                   ("left", ap (v "join") [v "l", bLeft (v "y"), v "tail"]),
                   ("_", put (v "r") (tBin (bSym (v "y")) (bLevel (v "y")) (v "left") (bRight (v "y"))))]
              (v "r")))))),
    ("firstChunk", rfn "firstChunk" ["t"] (lets [("nd", get (v "t"))]
        (ite (isTag (v "nd") 1) (snd (snd (v "nd")))
          (ite (isTag (v "nd") 2) (ap (v "firstChunk") [bLeft (snd (v "nd"))]) nil)))),
    -- (remove the element named `s`, at position `ps`, from the tree in `root`)
    ("treeRemove", fn ["tab", "root", "s", "ps"] (lets
        [("go", rfn "go" ["t", "path"] (lets [("node", get (v "t"))]
          (ite (isTag (v "node") 2)
            (lets [("b", snd (v "node"))]
              (ite (eq (bSym (v "b")) (v "s"))
                -- (s heads a chunk after the first: its node goes, the rest of its chunk joins the chunk before)
                (lets [("tail0", ap (v "firstChunk") [bRight (v "b")]),
                       ("tail", caseList (v "tail0") nil "_h" "tt" (v "tt")),
                       ("j", ap (v "join") [bLeft (v "b"), bRight (v "b"), v "tail"])]
                  (ap (v "replaceChild") [v "root", v "path", some (v "j")]))
                (lets [("wl", lt (v "ps") (ap (v "posOf") [v "tab", bSym (v "b")]))]
                  (ap (v "go") [ite (v "wl") (bLeft (v "b")) (bRight (v "b")), cons (tup [v "t", v "node", v "wl"]) (v "path")]))))
            (ite (isTag (v "node") 1)
              (lets [("h", fst (snd (v "node"))), ("chunk", snd (snd (v "node")))]
                (ite (not_ (eq (v "h") (v "s")))
                  (put (v "t") (tElem (v "h") (ap (v "without") [v "chunk", v "s"])))
                  (ite (lt (n 1) (ap (v "len") [v "chunk"]))
                    -- (s heads the first chunk: the chunk is named for its next element now)
                    (lets [("rest", caseList (v "chunk") nil "_h" "tt" (v "tt")),
                           ("e", fst (hd (v "rest"))),
                           ("leaf", within (txt "inputTree") (put (symTag (v "e") (txt "leaf")) (tElem (v "e") (v "rest"))))]
                      (ap (v "replaceChild") [v "root", v "path", some (v "leaf")]))
                    -- (s was the first chunk, alone: the next chunk is first now, and its node goes)
                    (caseList (v "path") (put (v "root") none) "st" "up"
                      (ap (v "replaceChild") [v "root", v "up", some (bRight (snd (tupAt (v "st") 1 3)))])))))
              unit))))]
        (caseOpt (get (v "root")) unit "t" (ap (v "go") [v "t", nil])))),
    -- (replace the element named `s`, at position `ps`, with `x`)
    ("treeReplace", fn ["tab", "root", "s", "ps", "x"] (lets
        [("go", rfn "go" ["t"] (lets [("node", get (v "t"))]
          (ite (isTag (v "node") 2)
            (ap (v "go") [ite (lt (v "ps") (ap (v "posOf") [v "tab", bSym (snd (v "node"))])) (bLeft (snd (v "node"))) (bRight (snd (v "node")))])
            (ite (isTag (v "node") 1)
              (put (v "t") (tElem (fst (snd (v "node"))) (ap (v "replaceSym") [snd (snd (v "node")), v "s", v "x"])))
              unit))))]
        (caseOpt (get (v "root")) unit "t" (ap (v "go") [v "t"])))) ]

/-- The list cell after position `i` (`inputList(i+1)`), or the head before position 0, as a pointer. -/
def listCell (i : Int) : Exp :=
  if i < 0 then pointer (symCall (txt "inputList") (txt "inputHead")) else pointer (symCall (txt "inputList") (n (i.toNat + 1)))

/-- The experiment, as drivers/ocaml/listtree.ml's `program` runs it (`tree` the mode; `edits` as (position, none for a
removal or the new value); `sort` for the merge sort on the list tree, the modes `sort-tree` and `sort-list`). Its
value is the output tree's values after the first run and after each repair. -/
def prog (tree : Bool) (size k seed : Nat) (edits : List (Nat × Option Nat)) (sort : Bool := false) : Exp :=
  -- (the driver's record of the list, outside the semantics: each position's neighbours, kept as removals go)
  let (_, _, editExps) := edits.foldl (fun (prev, next, acc) (p, e) =>
    let s := symOf (n (p + 1))
    let ex : Exp := match tree, e with
      | true, Option.none => ap (v "treeRemove") [v "posTab", v "root", s, n p]
      | true, Option.some x => ap (v "treeReplace") [v "posTab", v "root", s, n p, n x]
      | false, Option.none => put (listCell (prev.getD p 0)) (get (listCell p))
      | false, Option.some x => put (listCell (prev.getD p 0)) (some (tup [n x, s, listCell p]))
    let (prev, next) : Array Int × Array Int := match e with
      | Option.none =>
        let pp := prev.getD p 0
        let np := next.getD p 0
        let next := if pp >= 0 then next.set! pp.toNat np else next
        let prev := if np >= 0 then prev.set! np.toNat pp else prev
        (prev, next)
      | Option.some _ => (prev, next)
    (prev, next, acc ++ [ex]))
    ((Array.range size).map (fun (i : Nat) => (i : Int) - 1),
     (Array.range size).map (fun (i : Nat) => if i + 1 < size then (i : Int) + 1 else -1), ([] : List Exp))
  let posTab := (List.range size).foldr (fun i acc => cons (pair (symOf (n (i + 1))) (n i)) acc) nil
  lets (Lists.fns ++ shared ++ fns ++ editFns ++ (if sort then sortShared ++ sortTreeFns else [])) <|
  lets
    ([ ("posTab", posTab) ] ++ (if sort then [("le", fn ["x", "y"] (le (v "x") (v "y")))] else []) ++
    [ ("raw", ap (v "gen") [n seed, n 0, n size, n (size * 137)]),
      ("head", within (txt "inputList") (put (txt "inputHead") (ap (v "ofArray") [v "raw"]))),
      ("_", put (txt "(nilChunks)") (thunk none)),
      ("tree", thunkPut (txt "InTree") "inTree" (pair (n k) (v "head"))),
      ("root", timed "inputTree" (if tree then put (txt "treeRoot") (force (v "tree")) else force (v "tree"))),
      ("out", match tree, sort with
        | true, false => thunkPut (txt "OutTree") "outBodyTree" (v "root")
        | false, false => thunkPut (txt "OutTree") "outBodyList" (v "tree")
        | true, true => thunkPut (txt "OutTree") "sortBodyTree" (tup [n k, v "le", v "root"])
        | false, true => thunkPut (txt "OutTree") "sortBodyList" (tup [n k, v "le", v "tree"])),
      ("o0", ap (v "peekVals") [timed "outputTree" (force (v "out"))]) ]) <|
  cons (v "o0") (editExps.foldr (fun ex rest =>
    lets [("_", timed "edit" ex), ("o", ap (v "peekVals") [timed "repair" (force (v "out"))])] (cons (v "o") rest)) nil)

end Adapton.ListTree
