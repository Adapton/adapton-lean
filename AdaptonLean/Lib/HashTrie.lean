/-
Hash tries in the core calculus: finite maps from symbols whose lookups are themselves incremental, as adapton-ml's
`Hash_trie` (src/hash_trie.ml) makes them, effect for effect.

- A node is a cell named by the map version's name and its path (`name(/0110)`); a branch holds its children's
  pointers, not their contents. Every node keeps its subtree's number of keys first:
  a branch is `(size, (left, right))`, a leaf `(size, [(key, value), ...])`, its keys in adapton-ml's order
  (`Symbol.compare`: by hash, then structure).
- The empty map is the whole tree, to a fixed depth, built at once: each branch's right subtree first, then its left,
  then the branch itself (OCaml evaluates a constructor's arguments right to left).
- A key's path is the low `depth` bits of its symbol's hash, bit 0 first.
- A lookup reads the nodes on its key's path by projected gets: from a branch the child it takes, from the leaf the
  value under its key (as an option). There is no peeking.
- A new version (`add`) remakes the cells on one key's path, the leaf first and the root last, sharing the rest.

A map version is `(name, (depth, root))`, the root a pointer.
-/
import AdaptonLean.Core.Notation

namespace Adapton.HashTrie
open Exp Adapton.Notation

def or_ (a b : Exp) : Exp := ite a (bool true) b
/-- a projection path, as a list of step values (see `Value.project`) -/
def path : List Exp → Exp
  | [] => nil
  | s :: rest => cons s (path rest)
/-- the projection step: in a list of pairs, the value under `k` -/
def keyStep (k : Exp) : Exp := pair (n 2) k

def mName (m : Exp) : Exp := proj m 0 3
def mDepth (m : Exp) : Exp := proj m 1 3
def mRoot (m : Exp) : Exp := proj m 2 3

def fns : List (String × Exp) :=
  [ -- (the empty map's cells at `path` and below, the right subtree first; `lvl` is the path's length)
    ("trieEmptyNode", rfn "trieEmptyNode" ["name", "depth", "path", "lvl"]
      (lets [("contents", ite (eq (v "lvl") (v "depth")) (pair (n 0) nil)
                (lets [("r", ap (v "trieEmptyNode") [v "name", v "depth", prim .textCat (v "path") (txt "1"), add (v "lvl") (n 1)]),
                       ("l", ap (v "trieEmptyNode") [v "name", v "depth", prim .textCat (v "path") (txt "0"), add (v "lvl") (n 1)])]
                  (pair (n 0) (pair (v "l") (v "r")))))]
        (put (symCall (v "name") (v "path")) (v "contents")))),
    ("trieEmpty", fn ["name", "depth"]
      (tup [v "name", v "depth", ap (v "trieEmptyNode") [v "name", v "depth", txt "/", n 0]])),
    -- (a leaf's bindings with `k` set to `some v`, or removed for `none`, kept in order)
    ("trieUpdate", rfn "trieUpdate" ["k", "op", "l"] (caseList (v "l")
      (caseOpt (v "op") nil "x" (cons (pair (v "k") (v "x")) nil)) "kv" "rest"
      (ite (prim .symLt (v "k") (fst (v "kv")))
        (caseOpt (v "op") (v "l") "x" (cons (pair (v "k") (v "x")) (v "l")))
        (ite (eq (v "k") (fst (v "kv")))
          (caseOpt (v "op") (v "rest") "x" (cons (pair (v "k") (v "x")) (v "rest")))
          (cons (v "kv") (ap (v "trieUpdate") [v "k", v "op", v "rest"])))))),
    -- (the version `name`'s cell at `path` on `k`'s path, from `old`, the previous version's cell there: the cell's
    -- pointer, the keys below it now, and before)
    ("trieVersionNode", rfn "trieVersionNode" ["name", "depth", "path", "lvl", "k", "op", "old"]
      (lets [("nd", get (v "old"))]
        (ite (eq (v "lvl") (v "depth"))
          (lets [("kvs", ap (v "trieUpdate") [v "k", v "op", snd (v "nd")]),
                 ("cnt", ap (v "len") [v "kvs"]),
                 ("c", put (symCall (v "name") (v "path")) (pair (v "cnt") (v "kvs")))]
            (tup [v "c", v "cnt", fst (v "nd")]))
          (lets [("b", prim .hashBit (v "k") (v "lvl")),
                 ("l", fst (snd (v "nd"))),
                 ("r", snd (snd (v "nd"))),
                 ("sub", ap (v "trieVersionNode") [v "name", v "depth",
                    prim .textCat (v "path") (ite (eq (v "b") (n 0)) (txt "0") (txt "1")), add (v "lvl") (n 1),
                    v "k", v "op", ite (eq (v "b") (n 0)) (v "l") (v "r")]),
                 ("cnt", sub (add (fst (v "nd")) (proj (v "sub") 1 3)) (proj (v "sub") 2 3)),
                 ("c", put (symCall (v "name") (v "path"))
                    (ite (eq (v "b") (n 0)) (pair (v "cnt") (pair (proj (v "sub") 0 3) (v "r")))
                      (pair (v "cnt") (pair (v "l") (proj (v "sub") 0 3)))))]
            (tup [v "c", v "cnt", fst (v "nd")]))))),
    ("trieChange", fn ["m", "name", "k", "op"]
      (tup [v "name", mDepth (v "m"),
        proj (ap (v "trieVersionNode") [v "name", mDepth (v "m"), txt "/", n 0, v "k", v "op", mRoot (v "m")]) 0 3])),
    ("trieAdd", fn ["m", "name", "k", "x"] (ap (v "trieChange") [v "m", v "name", v "k", some (v "x")])),
    ("trieRemove", fn ["m", "name", "k"] (ap (v "trieChange") [v "m", v "name", v "k", none])),
    -- (a lookup: the cells on `k`'s path, each by a projected get)
    ("trieFindGo", rfn "trieFindGo" ["node", "i", "depth", "k"]
      (ite (eq (v "i") (v "depth"))
        (getAt (v "node") (path [n 1, keyStep (v "k")]))
        (ap (v "trieFindGo") [getAt (v "node") (path [n 1, prim .hashBit (v "k") (v "i")]), add (v "i") (n 1), v "depth", v "k"]))),
    ("trieFind", fn ["m", "k"] (ap (v "trieFindGo") [mRoot (v "m"), n 0, mDepth (v "m"), v "k"])),
    -- (the number of keys: the root's count, by one projected get)
    ("trieSize", fn ["m"] (getAt (mRoot (v "m")) (path [n 0]))),
    -- (every binding, in path order, each cell read whole)
    ("trieBindingsGo", rfn "trieBindingsGo" ["node", "lvl", "depth"] (lets [("nd", get (v "node"))]
      (ite (eq (v "lvl") (v "depth")) (snd (v "nd"))
        (lets [("r", ap (v "trieBindingsGo") [snd (snd (v "nd")), add (v "lvl") (n 1), v "depth"]),
               ("l", ap (v "trieBindingsGo") [fst (snd (v "nd")), add (v "lvl") (n 1), v "depth"])]
          (ap (v "append") [v "l", v "r"]))))),
    ("trieBindings", fn ["m"] (ap (v "trieBindingsGo") [mRoot (v "m"), n 0, mDepth (v "m")])) ]

/-- adapton-ml's `depth_for`, with no depth in use: the least depth whose leaves hold at most two keys on average. -/
def depthFor (keys : Nat) : Nat := go 62 0
where
  go : Nat → Nat → Nat
    | 0, d => d
    | f + 1, d => if 2 * 2 ^ d < keys && d < 61 then go f (d + 1) else d

end Adapton.HashTrie
