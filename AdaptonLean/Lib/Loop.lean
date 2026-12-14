/-
Loops as level trees in the core calculus, as adapton-ml's `Loop` (src/loop.ml) makes them, effect for effect: a
sequence of steps, each with a symbol, expanded into a balanced tree of thunks whose shape the symbols' levels decide,
so that a change to one step is repaired along its own path to the root.

A loop passes a value from each step to the next by destination passing: step `i` reads the value before it from a
cell (the previous step's destination, or the initial value's), and puts its own into a cell named by its symbol. The
tree's thunks force their left subtree, their own chunk, then their right subtree.

Chunks: a new chunk starts at each step whose symbol has whole level `k` or above (`k = 0`: a chunk a step). A chunk is
one thunk that runs its steps in order.

Names, within the loop's name `n`, for a chunk whose first step has symbol `s`: its thunk `n(s-step)`, its tree node
`n(s-node)`; each step's destination `n(s-value)`; the initial value's cell `n(init)`.

A loop is `(name, symbols, inputs, destinations, init, chunks, root, f)`: lists where adapton-ml has arrays, each chunk
`(first, stop)`, the root an optional pointer, `f` the step function (`f before s x`).

`fns` are the loop's functions, `loopMake`, `loopRun`, `loopReplace`, `loopValueAfter` and `loopChunkCount` the ones to
call; bind `Lists.fns` before them.
-/
import AdaptonLean.Lib.Lists

namespace Adapton.Loop
open Exp Adapton.Notation

-- the parts of a loop
def lpName (l : Exp) : Exp := tupAt l 0 8
def lpSyms (l : Exp) : Exp := tupAt l 1 8
def lpInputs (l : Exp) : Exp := tupAt l 2 8
def lpValues (l : Exp) : Exp := tupAt l 3 8
def lpInit (l : Exp) : Exp := tupAt l 4 8
def lpChunks (l : Exp) : Exp := tupAt l 5 8
def lpRoot (l : Exp) : Exp := tupAt l 6 8
def lpF (l : Exp) : Exp := tupAt l 7 8

/-- the loop with its root, or its inputs, replaced -/
def withPart (l : Exp) (i : Nat) (x : Exp) : Exp :=
  tup ((List.range 8).map fun j => if j == i then x else tupAt l j 8)

def fns : List (String × Exp) :=
  [ -- (two list helpers the loop needs)
    ("seconds", rfn "seconds" ["l"] (caseList (v "l") nil "h" "t" (cons (snd (v "h")) (ap (v "seconds") [v "t"])))),
    ("setNth", rfn "setNth" ["l", "i", "x"] (caseList (v "l") nil "h" "t"
      (ite (eq (v "i") (n 0)) (cons (v "x") (v "t")) (cons (v "h") (ap (v "setNth") [v "t", sub (v "i") (n 1), v "x"]))))),
    -- (the destinations: pointers, nothing put)
    ("lpValueCells", rfn "lpValueCells" ["name", "syms"] (caseList (v "syms") nil "s" "t"
      (cons (pointer (symCall (v "name") (symTag (v "s") (txt "value")))) (ap (v "lpValueCells") [v "name", v "t"])))),
    -- (the steps that start a chunk, from `i` on)
    ("lpStarts", rfn "lpStarts" ["syms", "i", "k"] (caseList (v "syms") nil "s" "t"
      (lets [("rest", ap (v "lpStarts") [v "t", add (v "i") (n 1), v "k"])]
        (ite (or_ (eq (v "i") (n 0)) (le (v "k") (prim .div (symLevel (v "s")) levelUnitE))) (cons (v "i") (v "rest")) (v "rest"))))),
    ("lpChunksOf", rfn "lpChunksOf" ["starts", "cnt"] (caseList (v "starts") nil "a" "t"
      (cons (pair (v "a") (caseList (v "t") (v "cnt") "b" "_r" (v "b"))) (ap (v "lpChunksOf") [v "t", v "cnt"])))),
    ("lpChunkOf", rfn "lpChunkOf" ["chunks", "c", "i"] (caseList (v "chunks") (v "c") "ch" "t"
      (ite (lt (v "i") (snd (v "ch"))) (v "c") (ap (v "lpChunkOf") [v "t", add (v "c") (n 1), v "i"])))),
    -- (a chunk: each of its steps in order, its value from the one before, put in its destination)
    ("lpRunChunk", fn ["a"] (destr ["f", "before0", "steps0"] (v "a")
      (lets [("go", rfn "go" ["before", "steps"] (caseList (v "steps") unit "st" "rest"
                (destr ["s", "x", "dest"] (v "st")
                  (lets [("val", ap (v "f") [v "before", v "s", v "x"]), ("_", put (v "dest") (v "val"))]
                    (ap (v "go") [v "dest", v "rest"])))))]
        (ap (v "go") [v "before0", v "steps0"])))),
    -- (a tree node: its left subtree, its chunk, its right subtree, in that order)
    ("lpRunNode", fn ["a"] (destr ["l", "chunk", "r"] (v "a")
      (lets [("_", caseOpt (v "l") unit "x" (force (v "x"))), ("_", force (v "chunk")), ("_", caseOpt (v "r") unit "x" (force (v "x")))]
        unit))),
    ("lpStepsOf", rfn "lpStepsOf" ["lp", "j", "stop"] (ite (lt (v "j") (v "stop"))
      (cons (tup [ap (v "nth") [lpSyms (v "lp"), v "j"], ap (v "nth") [lpInputs (v "lp"), v "j"], ap (v "nth") [lpValues (v "lp"), v "j"]])
        (ap (v "lpStepsOf") [v "lp", add (v "j") (n 1), v "stop"]))
      nil)),
    ("lpChunkThunk", fn ["lp", "c"] (lets
      [("ch", ap (v "nth") [lpChunks (v "lp"), v "c"]),
       ("before", ite (eq (fst (v "ch")) (n 0)) (lpInit (v "lp")) (ap (v "nth") [lpValues (v "lp"), sub (fst (v "ch")) (n 1)])),
       ("steps", ap (v "lpStepsOf") [v "lp", fst (v "ch"), snd (v "ch")])]
      (thunkPut (symCall (lpName (v "lp")) (symTag (ap (v "nth") [lpSyms (v "lp"), fst (v "ch")]) (txt "step"))) "lpRunChunk"
        (tup [lpF (v "lp"), v "before", v "steps"])))),
    ("lpChunkThunks", rfn "lpChunkThunks" ["lp", "c", "cnt"] (ite (lt (v "c") (v "cnt"))
      (lets [("t", ap (v "lpChunkThunk") [v "lp", v "c"])] (cons (v "t") (ap (v "lpChunkThunks") [v "lp", add (v "c") (n 1), v "cnt"])))
      nil)),
    ("lpLevel", fn ["lp", "c"] (symLevel (ap (v "nth") [lpSyms (v "lp"), fst (ap (v "nth") [lpChunks (v "lp"), v "c"])]))),
    -- (in a range of chunks, the one whose first symbol has the highest level, the first on a tie)
    ("lpSplit", rfn "lpSplit" ["lp", "best", "c", "hi"] (ite (lt (v "c") (v "hi"))
      (ap (v "lpSplit") [v "lp", ite (lt (ap (v "lpLevel") [v "lp", v "best"]) (ap (v "lpLevel") [v "lp", v "c"])) (v "c") (v "best"), add (v "c") (n 1), v "hi"])
      (v "best"))),
    ("lpTree", rfn "lpTree" ["lp", "thunks", "lo", "hi"] (ite (le (v "hi") (v "lo")) none
      (lets [("c", ap (v "lpSplit") [v "lp", v "lo", add (v "lo") (n 1), v "hi"]),
             ("l", ap (v "lpTree") [v "lp", v "thunks", v "lo", v "c"]),
             ("r", ap (v "lpTree") [v "lp", v "thunks", add (v "c") (n 1), v "hi"])]
        (some (thunkPut (symCall (lpName (v "lp")) (symTag (ap (v "nth") [lpSyms (v "lp"), fst (ap (v "nth") [lpChunks (v "lp"), v "c"])]) (txt "node")))
          "lpRunNode" (tup [v "l", ap (v "nth") [v "thunks", v "c"], v "r"])))))),
    -- (`make ~name ~k items ~init f`: nothing runs until `loopRun`)
    ("loopMake", fn ["name", "k", "items", "init", "f"] (lets
      [("syms", ap (v "firsts") [v "items"]),
       ("inputs", ap (v "seconds") [v "items"]),
       ("values", ap (v "lpValueCells") [v "name", v "syms"]),
       ("initc", put (symCall (v "name") (txt "init")) (v "init")),
       ("chunks", ap (v "lpChunksOf") [ap (v "lpStarts") [v "syms", n 0, v "k"], ap (v "len") [v "syms"]]),
       ("lp", tup [v "name", v "syms", v "inputs", v "values", v "initc", v "chunks", none, v "f"]),
       ("thunks", ap (v "lpChunkThunks") [v "lp", n 0, ap (v "len") [v "chunks"]])]
      (withPart (v "lp") 6 (ap (v "lpTree") [v "lp", v "thunks", n 0, ap (v "len") [v "chunks"]])))),
    -- (bring the loop up to date, and get the last value)
    ("loopRun", fn ["lp"] (lets [("_", caseOpt (lpRoot (v "lp")) unit "r" (force (v "r")))]
      (lets [("cnt", ap (v "len") [lpValues (v "lp")])]
        (get (ite (eq (v "cnt") (n 0)) (lpInit (v "lp")) (ap (v "nth") [lpValues (v "lp"), sub (v "cnt") (n 1)])))))),
    -- (step `i` a new input: its chunk's thunk put again; the loop with the new input)
    ("loopReplace", fn ["lp", "i", "x"] (lets
      [("lp2", withPart (v "lp") 2 (ap (v "setNth") [lpInputs (v "lp"), v "i", v "x"])),
       ("_", ap (v "lpChunkThunk") [v "lp2", ap (v "lpChunkOf") [lpChunks (v "lp2"), n 0, v "i"]])]
      (v "lp2"))),
    ("loopValueAfter", fn ["lp", "i"] (ap (v "nth") [lpValues (v "lp"), v "i"])),
    ("loopChunkCount", fn ["lp"] (ap (v "len") [lpChunks (v "lp")])) ]

end Adapton.Loop
