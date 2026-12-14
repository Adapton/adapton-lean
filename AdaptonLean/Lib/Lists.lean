/-
Pure list functions in the core calculus, no graph effects: lengths, indexing, reversal, append, and the pair-list
helpers the experiments share. Split out of MergeSort.lean, where they began.
-/
import AdaptonLean.Core.Notation

namespace Adapton.Lists
open Exp Adapton.Notation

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

end Adapton.Lists
