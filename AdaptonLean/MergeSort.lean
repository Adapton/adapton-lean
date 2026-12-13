/-
adapton-consensus's standard experiment in the core calculus: report 92's lazy, incremental, chunked merge sort with the
balanced cut, over a list of named cells, the whole output demanded as a level tree, then removals, each repaired.

It follows Fumola's program as adapton-ml ports it (src/level_tree.ml, src/list.ml, src/random.ml, src/counters.ml and
adapton-consensus's drivers/ocaml/consensus.ml): the same names for every cell and thunk, the same effects in the same
order. Chunks are lists; a merge accumulates its chunk as cons cells and reverses it. A thunk's identity is its body
and the variables it names, so every memoized call here is `f(arg)`, naming just the function and its argument, as
adapton-ml's thunks are (function, argument).

Records and variants are nested pairs:
- a list cell: (element, symbol, next cell);
- a chunk cell: (chunk, name, next thunk);
- a level tree: (0, ()) empty, (1, (symbol, x)) an element, (2, (symbol, level, left, right)) a division.
-/
import AdaptonLean.Engine

namespace Adapton.MergeSort
open Exp

/-! ## A little notation for writing programs -/

def v (x : String) : Exp := var x
def txt (s : String) : Exp := sym (.text s)
def n (k : Nat) : Exp := nat k
def fn : List String → Exp → Exp
  | [], b => b
  | x :: xs, b => lam x (fn xs b)
/-- a recursive function of several arguments, curried -/
def rfn (f : String) : List String → Exp → Exp
  | [], b => b
  | x :: xs, b => fix f x (fn xs b)
def ap (f : Exp) (args : List Exp) : Exp := args.foldl app f
def tup : List Exp → Exp
  | [] => unit
  | [a] => a
  | a :: rest => pair a (tup rest)
/-- the `i`th of an `k`-tuple -/
def proj (e : Exp) : Nat → Nat → Exp
  | 0, 1 => e
  | 0, _ => fst e
  | i + 1, k => proj (snd e) i (k - 1)
def lets : List (String × Exp) → Exp → Exp
  | [], b => b
  | (x, e) :: r, b => lett x e (lets r b)
/-- `let (x₁, …, xₖ) = e in b` -/
def destr (xs : List String) (e : Exp) (b : Exp) : Exp :=
  let t := "$" ++ ",".intercalate xs
  lett t e (lets ((List.range xs.length).zip xs |>.map fun (i, x) => (x, proj (v t) i xs.length)) b)
def add (a b : Exp) : Exp := prim .add a b
def sub (a b : Exp) : Exp := prim .sub a b
def lt (a b : Exp) : Exp := prim .lt a b
def le (a b : Exp) : Exp := prim .le a b
def eq (a b : Exp) : Exp := prim .eq a b
def not_ (a : Exp) : Exp := ite a (bool false) (bool true)
def and_ (a b : Exp) : Exp := ite a b (bool false)
/-- the value in an option known to be `some` -/
def oget (e : Exp) : Exp := caseOpt e unit "$o" (v "$o")
def hd (e : Exp) : Exp := caseList e unit "$h" "$t" (v "$h")

/-- `force (name := thunk { f(arg) })`: a memoized call, the thunk naming only `f` and its argument -/
def memo (name : Exp) (f : String) (arg : Exp) : Exp :=
  lett "$a" arg (force (put name (thunk (app (v f) (v "$a")))))
/-- `name := thunk { f(arg) }`, not forced -/
def thunkPut (name : Exp) (f : String) (arg : Exp) : Exp :=
  lett "$a" arg (put name (thunk (app (v f) (v "$a"))))
/-- `Counters.add(name, k)`: the counter's cell, named by the counter alone, read without an edge and poked -/
def counterAdd (name : String) (k : Exp) : Exp := poke (txt name) (add k (peek (txt name) (n 0)))

def levelUnitE : Exp := n levelUnit
def stickyName : Exp := symCall (txt "levelTree") (txt "stickyLevel")
/-- (no level reaches this) -/
def never : Exp := n (2 ^ 62)
def isSticky (s : Exp) : Exp := le (peek stickyName never) (symLevel s)
def chunkBoundary (s k : Exp) : Exp := le (prim .mul k levelUnitE) (symLevel s)
def levelLte (level parent : Exp) : Exp := caseOpt parent (bool true) "$p" (le level (v "$p"))

def tEmpty : Exp := pair (n 0) unit
def tElem (s x : Exp) : Exp := pair (n 1) (pair s x)
def tBin (s l left right : Exp) : Exp := pair (n 2) (tup [s, l, left, right])

-- the parts of a list cell and of a chunk cell
def elemOf (c : Exp) : Exp := proj c 0 3
def symOfCell (c : Exp) : Exp := proj c 1 3
def nextOf (c : Exp) : Exp := proj c 2 3
def chunkOf (c : Exp) : Exp := proj c 0 3
def nameOf (c : Exp) : Exp := proj c 1 3

/-! ## The program: its functions, bound in order, then the experiment -/

/-- Pure list functions (no graph effects). -/
def listFns : List (String × Exp) :=
  [ ("len", rfn "len" ["l"] (caseList (v "l") (n 0) "h" "t" (add (n 1) (ap (v "len") [v "t"])))),
    ("nth", rfn "nth" ["l", "i"] (caseList (v "l") unit "h" "t" (ite (eq (v "i") (n 0)) (v "h") (ap (v "nth") [v "t", sub (v "i") (n 1)])))),
    ("revOnto", rfn "revOnto" ["l", "acc"] (caseList (v "l") (v "acc") "h" "t" (ap (v "revOnto") [v "t", cons (v "h") (v "acc")]))),
    ("append", rfn "append" ["l", "r"] (caseList (v "l") (v "r") "h" "t" (cons (v "h") (ap (v "append") [v "t", v "r"])))),
    ("swapAll", rfn "swapAll" ["l"] (caseList (v "l") nil "h" "t" (cons (pair (snd (v "h")) (fst (v "h"))) (ap (v "swapAll") [v "t"])))),
    ("firsts", rfn "firsts" ["l"] (caseList (v "l") nil "h" "t" (cons (fst (v "h")) (ap (v "firsts") [v "t"])))),
    -- (the pairs whose symbol, first, is not `s`; whether any is)
    ("without", rfn "without" ["l", "s"] (caseList (v "l") nil "h" "t"
        (ite (eq (fst (v "h")) (v "s")) (ap (v "without") [v "t", v "s"]) (cons (v "h") (ap (v "without") [v "t", v "s"]))))),
    ("hasSym", rfn "hasSym" ["l", "s"] (caseList (v "l") (bool false) "h" "t"
        (ite (eq (fst (v "h")) (v "s")) (bool true) (ap (v "hasSym") [v "t", v "s"])))),
    -- (a stable insertion sort by `le` on the first of each pair: an element goes before the first not below it)
    ("ins", rfn "ins" ["le", "x", "l"] (caseList (v "l") (cons (v "x") nil) "y" "r"
        (ite (ap (v "le") [fst (v "x"), fst (v "y")]) (cons (v "x") (v "l")) (cons (v "y") (ap (v "ins") [v "le", v "x", v "r"]))))),
    ("isort", rfn "isort" ["le", "l"] (caseList (v "l") nil "h" "t" (ap (v "ins") [v "le", v "h", ap (v "isort") [v "le", v "t"]]))) ]

/-- The input: Fumola's randomInput (a Lehmer generator in wrapping 32-bit arithmetic), sticky symbols, chunks. -/
def inputFns : List (String × Exp) :=
  [ ("gen", rfn "gen" ["s", "i", "k", "max"] (ite (lt (v "i") (v "k"))
        (lets [("s2", prim .mod (prim .mod (prim .mul (v "s") (n 48271)) (n 4294967296)) (n 2147483647))]
          (cons (pair (symOf (add (v "i") (n 1))) (prim .mod (v "s2") (v "max"))) (ap (v "gen") [v "s2", add (v "i") (n 1), v "k", v "max"])))
        nil)),
    ("stickySymGo", rfn "stickySymGo" ["s", "j"] (lets [("d", symCall (v "s") (symOf (v "j")))]
        (ite (isSticky (v "d")) (ap (v "stickySymGo") [v "s", add (v "j") (n 1)]) (v "d")))),
    ("stickySymbol", fn ["s"] (ite (isSticky (v "s")) (ap (v "stickySymGo") [v "s", n 1]) (v "s"))),
    ("stickyInput", rfn "stickyInput" ["a"] (caseList (v "a") nil "h" "t"
        (lets [("r", ap (v "stickyInput") [v "t"])]
          (ite (isSticky (fst (v "h")))
            (cons (v "h") (cons (pair (ap (v "stickySymbol") [fst (v "h")]) (snd (v "h"))) (v "r")))
            (cons (v "h") (v "r")))))),
    ("span", rfn "span" ["l", "k"] (caseList (v "l") (pair nil nil) "h" "t"
        (ite (and_ (not_ (chunkBoundary (fst (v "h")) (v "k"))) (not_ (isSticky (fst (v "h")))))
          (lets [("r", ap (v "span") [v "t", v "k"])] (pair (cons (v "h") (fst (v "r"))) (snd (v "r"))))
          (pair nil (v "l"))))),
    ("chunkInput", rfn "chunkInput" ["a", "k"] (caseList (v "a") nil "h" "t"
        (ite (isSticky (fst (v "h")))
          (cons (pair (fst (v "h")) nil) (ap (v "chunkInput") [v "t", v "k"]))
          (lets [("r", ap (v "span") [v "t", v "k"])]
            (cons (pair (fst (v "h")) (cons (v "h") (fst (v "r")))) (ap (v "chunkInput") [snd (v "r"), v "k"])))))),
    -- (List.of_array: the cell after each element named by its symbol, made from the end)
    ("ofArray", rfn "ofArray" ["items"] (caseList (v "items") none "h" "t"
        (lets [("rest", ap (v "ofArray") [v "t"]), ("nxt", put (fst (v "h")) (v "rest"))]
          (some (tup [snd (v "h"), fst (v "h"), v "nxt"]))))) ]

/-- The chunked merge sort. -/
def sortFns : List (String × Exp) :=
  [ ("leafSort", fn ["a"] (destr ["name", "elems", "nil", "le"] (v "a")
        (lets [("_", counterAdd "chunkElements" (ap (v "len") [v "elems"])), ("_", counterAdd "chunks" (n 1))]
          (some (tup [ap (v "isort") [v "le", ap (v "swapAll") [v "elems"]], v "name", v "nil"]))))),
    -- (two sorted chunk streams merged a chunk at a time; the rest of the merge a thunk named by the element that
    -- starts the next chunk)
    ("cmb", rfn "cmb" ["a"] (destr ["xc0", "i0", "yc0", "j0", "k", "nil", "le"] (v "a")
        (lets [("loop", rfn "loop" ["xc", "i", "yc", "j", "acc", "cnt"]
          (lets [("emit", fn ["mkNext"] (lets
                    [("_", counterAdd "chunkMerged" (v "cnt")),
                     ("nx", app (v "mkNext") unit),
                     ("chunk", ap (v "revOnto") [v "acc", nil])]
                    (some (tup [v "chunk", snd (hd (v "chunk")), v "nx"])))),
                 ("takeX", caseOpt (v "xc") (caseOpt (v "yc") none "_y" (some (bool false))) "x"
                    (caseOpt (v "yc") (some (bool true)) "y"
                      (some (ap (v "le") [fst (ap (v "nth") [chunkOf (v "x"), v "i"]), fst (ap (v "nth") [chunkOf (v "y"), v "j"])]))))]
            (caseOpt (v "takeX")
              (ite (eq (v "cnt") (n 0)) none (app (v "emit") (lam "_u" (v "nil"))))
              "tx"
              (lets [("e", ite (v "tx") (ap (v "nth") [chunkOf (oget (v "xc")), v "i"]) (ap (v "nth") [chunkOf (oget (v "yc")), v "j"]))]
                (ite (and_ (lt (n 0) (v "cnt")) (chunkBoundary (snd (v "e")) (v "k")))
                  (app (v "emit") (lam "_u" (thunkPut (snd (v "e")) "cmb" (tup [v "xc", v "i", v "yc", v "j", v "k", v "nil", v "le"]))))
                  (lets [("acc2", cons (v "e") (v "acc")), ("len2", add (v "cnt") (n 1))]
                    (ite (v "tx")
                      (lets [("cc", oget (v "xc"))]
                        (ite (lt (add (v "i") (n 1)) (ap (v "len") [chunkOf (v "cc")]))
                          (ap (v "loop") [v "xc", add (v "i") (n 1), v "yc", v "j", v "acc2", v "len2"])
                          (lets [("xc2", force (nextOf (v "cc")))] (ap (v "loop") [v "xc2", n 0, v "yc", v "j", v "acc2", v "len2"]))))
                      (lets [("cc", oget (v "yc"))]
                        (ite (lt (add (v "j") (n 1)) (ap (v "len") [chunkOf (v "cc")]))
                          (ap (v "loop") [v "xc", v "i", v "yc", add (v "j") (n 1), v "acc2", v "len2"])
                          (lets [("yc2", force (nextOf (v "cc")))] (ap (v "loop") [v "xc", v "i", v "yc2", n 0, v "acc2", v "len2"])))))))))))]
          (ap (v "loop") [v "xc0", v "i0", v "yc0", v "j0", nil, n 0])))),
    ("chunkCount", rfn "chunkCount" ["k", "l"] (caseOpt (v "l") (v "k") "c" (ap (v "chunkCount") [add (v "k") (n 1), get (nextOf (v "c"))]))),
    -- (the cut of a run of k >= 2 cells: the highest symbol level among positions k/3 to k - k/3, ties to the later)
    ("cutGo", rfn "cutGo" ["cur", "i", "lo", "hi", "best"] (ite (le (v "i") (v "hi"))
        (caseOpt (v "cur") (v "best") "d"
          (lets [("best2", ite (le (v "lo") (v "i"))
                    (lets [("l", symLevel (symOfCell (v "d")))]
                      (caseOpt (v "best") (some (tup [v "i", v "cur", symOfCell (v "d"), v "l"])) "b"
                        (ite (lt (v "l") (proj (v "b") 3 4)) (v "best") (some (tup [v "i", v "cur", symOfCell (v "d"), v "l"])))))
                    (v "best"))]
            (ite (le (add (v "i") (n 1)) (v "hi"))
              (lets [("nx", get (nextOf (v "d")))] (ap (v "cutGo") [v "nx", add (v "i") (n 1), v "lo", v "hi", v "best2"]))
              (v "best2"))))
        (v "best"))),
    ("balancedCut", fn ["next", "first", "k"] (lets
        [("t", prim .div (v "k") (n 3)),
         ("lo", ite (lt (v "t") (n 1)) (n 1) (v "t")),
         ("hi", ite (lt (v "t") (n 1)) (sub (v "k") (n 1)) (sub (v "k") (v "t"))),
         ("cur", get (v "next")),
         ("best", ap (v "cutGo") [v "cur", n 1, v "lo", v "hi", none])]
        (caseOpt (v "best") (tup [v "lo", get (v "next"), v "first"]) "b"
          (tup [proj (v "b") 0 4, proj (v "b") 1 4, proj (v "b") 2 4])))),
    -- (a run of chunks, or, flagged, the right side of one: Fumola's balancedChunkRun and its right-hand closure)
    ("bcr", rfn "bcr" ["a"] (ite (fst (v "a"))
        (destr ["cell", "k", "best", "kk", "le", "nil"] (snd (v "a"))
          (ap (v "bcr") [pair (bool false) (tup [v "cell", sub (v "k") (v "best"), v "kk", v "le", v "nil"])]))
        (destr ["xs", "k", "kk", "le", "nil"] (snd (v "a"))
          (caseOpt (v "xs") none "c"
            (ite (le (v "k") (n 1))
              (ite (eq (ap (v "len") [elemOf (v "c")]) (n 0)) none
                (memo (symCall (txt "chunkSort") (symOfCell (v "c"))) "leafSort" (tup [symOfCell (v "c"), elemOf (v "c"), v "nil", v "le"])))
              (destr ["best", "bestCell", "cut"] (ap (v "balancedCut") [nextOf (v "c"), symOfCell (v "c"), v "k"])
                (lets [("left", memo (symCall (v "cut") (txt "CL")) "bcr" (pair (bool false) (tup [v "xs", v "best", v "kk", v "le", v "nil"]))),
                       ("right", memo (symCall (v "cut") (txt "CR")) "bcr" (pair (bool true) (tup [v "bestCell", v "k", v "best", v "kk", v "le", v "nil"])))]
                  (within (symCall (txt "cmerge") (v "cut")) (ap (v "cmb") [tup [v "left", n 0, v "right", n 0, v "kk", v "nil", v "le"]]))))))))),
    ("balancedResult", fn ["a"] (destr ["head", "kk", "le", "nil"] (v "a")
        (lets [("xs", get (v "head")), ("cnt", ap (v "chunkCount") [n 0, v "xs"])]
          (ap (v "bcr") [pair (bool false) (tup [v "xs", v "cnt", v "kk", v "le", v "nil"])])))),
    ("balancedChunkSortBy", fn ["head", "kk", "le"] (lets
        [("nil", put (txt "(nilChunks)") (thunk none))]
        (thunkPut (txt "balancedChunkResult") "balancedResult" (tup [v "head", v "kk", v "le", v "nil"])))) ]

/-- The output as a level tree, its elements, and the edit. -/
def outputFns : List (String × Exp) :=
  [ ("outLeaf", fn ["s", "chunk"] (put (symTag (v "s") (txt "oelement")) (tElem (v "s") (v "chunk")))),
    -- (Fumola's chunkTreeRec, or, flagged, its `orec1` closure: the rest forced first)
    ("ctr", rfn "ctr" ["a"] (ite (fst (v "a"))
        (destr ["cl", "left", "parent"] (snd (v "a"))
          (lets [("rest", force (nextOf (v "cl")))] (ap (v "ctr") [pair (bool false) (tup [v "rest", v "left", v "parent"])])))
        (destr ["c", "left", "parent"] (snd (v "a"))
          (caseOpt (v "c") (pair (v "left") none) "cl"
            (lets [("level", symLevel (nameOf (v "cl")))]
              (ite (levelLte (v "level") (v "parent"))
                (lets [("rl", ap (v "outLeaf") [nameOf (v "cl"), chunkOf (v "cl")]),
                       ("r", memo (symTag (nameOf (v "cl")) (txt "orec1")) "ctr" (pair (bool true) (tup [v "cl", v "rl", some (v "level")]))),
                       ("left2", put (symTag (nameOf (v "cl")) (txt "obinary")) (tBin (nameOf (v "cl")) (v "level") (v "left") (fst (v "r"))))]
                  (memo (symTag (nameOf (v "cl")) (txt "orec2")) "ctr" (pair (bool false) (tup [snd (v "r"), v "left2", v "parent"]))))
                (pair (v "left") (v "c")))))))),
    ("chunkStreamTree", fn ["c"] (caseOpt (v "c") none "c0"
        (lets [("rest", force (nextOf (v "c0"))), ("leaf", ap (v "outLeaf") [nameOf (v "c0"), chunkOf (v "c0")])]
          (some (fst (ap (v "ctr") [pair (bool false) (tup [v "rest", v "leaf", none])])))))),
    ("outBody", fn ["sorted"] (within (txt "outputTree") (ap (v "chunkStreamTree") [force (v "sorted")]))),
    -- (the elements of an output tree, in order, each cell read)
    ("walk", rfn "walk" ["t"] (lets [("nd", get (v "t"))]
        (ite (eq (fst (v "nd")) (n 0)) nil
          (ite (eq (fst (v "nd")) (n 1)) (ap (v "firsts") [snd (snd (v "nd"))])
            (lets [("l", ap (v "walk") [proj (snd (v "nd")) 2 4]), ("r", ap (v "walk") [proj (snd (v "nd")) 3 4])]
              (ap (v "append") [v "l", v "r"])))))),
    ("vals", fn ["t"] (caseOpt (v "t") nil "r" (ap (v "walk") [v "r"]))),
    -- (List.Edit: replace the element at a cell; remove the element at a cell)
    ("replace", fn ["p", "el"] (caseOpt (get (v "p")) unit "c" (put (v "p") (some (tup [v "el", symOfCell (v "c"), nextOf (v "c")]))))),
    ("remove", fn ["p"] (caseOpt (get (v "p")) unit "c" (lets [("r", get (nextOf (v "c")))] (put (v "p") (v "r"))))),
    -- (Fumola's chunkRemove: from its chunk; if it began the chunk, the rest joins the chunk before, unless that is a
    -- placeholder's, or the chunk is renamed for its next element)
    ("chunkRemove", rfn "chunkRemove" ["cur", "prev", "s"] (caseOpt (get (v "cur")) unit "c"
        (ite (eq (symOfCell (v "c")) (v "s"))
          (lets [("ln", ap (v "len") [elemOf (v "c")]),
                 ("rest", ite (eq (v "ln") (n 0)) nil (caseList (elemOf (v "c")) nil "_h" "t" (v "t"))),
                 ("otherwise", lam "_u" (caseList (v "rest") (ap (v "remove") [v "cur"]) "rh" "_rt"
                    (put (v "cur") (some (tup [v "rest", fst (v "rh"), nextOf (v "c")])))))]
            (caseOpt (v "prev") (app (v "otherwise") unit) "p"
              (ite (not_ (isSticky (symOfCell (oget (get (v "p"))))))
                (lets [("pc", oget (get (v "p"))),
                       ("_", ap (v "replace") [v "p", ap (v "append") [elemOf (v "pc"), v "rest"]])]
                  (ap (v "remove") [v "cur"]))
                (app (v "otherwise") unit))))
          (ite (ap (v "hasSym") [elemOf (v "c"), v "s"])
            (ap (v "replace") [v "cur", ap (v "without") [elemOf (v "c"), v "s"]])
            (lets [("nx", nextOf (oget (get (v "cur"))))] (ap (v "chunkRemove") [v "nx", some (v "cur"), v "s"])))))) ]

/-- The experiment, as adapton-consensus's drivers run it: the input made and sorted, the output forced, then each
removal followed by a force of the output. Its value is the output after each force, in order. -/
def prog (size k stickyAbove seed : Nat) (removals : List Nat) : Exp :=
  lets (listFns ++ inputFns ++ sortFns ++ outputFns) <|
  lets
    [ ("le", fn ["x", "y"] (le (v "x") (v "y"))),
      ("_", put stickyName (n ((k + stickyAbove) * levelUnit))),
      ("raw", ap (v "gen") [n seed, n 0, n size, n (size * 137)]),
      ("chunks", ap (v "chunkInput") [ap (v "stickyInput") [v "raw"], n k]),
      ("head", within (txt "inputList") (put (txt "inputHead") (ap (v "ofArray") [v "chunks"]))),
      ("sorted", within (txt "mergeSort") (ap (v "balancedChunkSortBy") [v "head", n k, v "le"])),
      ("outTree", thunkPut (txt "OutTree") "outBody" (v "sorted")),
      ("o0", ap (v "vals") [force (v "outTree")]),
      ("edits", rfn "edits" ["ps"] (caseList (v "ps") nil "p" "rest"
        (lets [("_", ap (v "chunkRemove") [v "head", none, ap (v "stickySymbol") [fst (ap (v "nth") [v "raw", v "p"])]]),
               ("o", ap (v "vals") [force (v "outTree")])]
          (cons (v "o") (ap (v "edits") [v "rest"]))))) ] <|
  cons (v "o0") (ap (v "edits") [removals.foldr (fun p acc => cons (n p) acc) nil])

end Adapton.MergeSort
