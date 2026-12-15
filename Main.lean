/-
The executable, `adapton-lean`. Its commands (adapton-consensus's tools/run.py and CI call the first two):

- `mergesort NAME N K STICKY_ABOVE SEED p,q,... history.json [derivation.txt]`: the standard experiment
  (Experiments/MergeSort.lean), as adapton-consensus's drivers run it;
- `typecheck [history] NAME SHAPE N K i:kind,... history.json [derivation.txt]`: the second experiment
  (Experiments/Typecheck.lean);
- `listtree history NAME MODE N K SEED p:remove,p:VALUE,... history.json [derivation.txt]`: the list-tree experiments
  (Experiments/ListTree.lean), MODE `list` or `tree`, or `sort-list` or `sort-tree` for the merge sort on the list
  tree, as adapton-consensus's OCaml driver (drivers/ocaml/listtree.ml) takes them;
- `test`: the tests run compiled (Tests/Compiled.lean);
- `stress N EDITS MODE`: the timing probe (Experiments/Stress.lean);
- `history`, `derivation` or `derivation-engine` `PROGRAM`: a small program's history as JSON, its derivation as an
  outline, or the derivation's graphical part (the programs are Tests/Kernel.lean's).
-/
import AdaptonLean
import Std.Data.TreeMap

open Adapton

/-! ## Small programs, and the timing probe -/

/-- The programs `history`, `derivation` and `derivation-engine` know. -/
def programs : List (String × Exp) :=
  [ ("test_events", Tests.testEventsProg),
    ("test_poke_events", Tests.testPokeEventsProg),
    ("test_poke_signals", Tests.testPokeSignalsProg false),
    ("test_poke_signals_repair", Tests.testPokeSignalsProg true),
    ("sum_doubles", Tests.sumDoublesProg),
    ("test_timed", Tests.testTimedProg) ]

def usage : String :=
  "usage: adapton-lean (history|derivation) PROGRAM\n  programs: " ++ ", ".intercalate (programs.map (·.1))

/-- The feasibility probe: time a run, its history, and (with `json` in the mode) its JSON. -/
def stress (σ : Type) [Store σ] (n edits : Nat) (mode : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  match runWith σ 100000000 (Stress.prog n edits) with
  | .error msg => IO.eprintln s!"error: {msg}"; pure 1
  | .ok (_, s) =>
    let t1 ← IO.monoMsNow
    let d := s.deriv
    let h := d.history
    let ev := h.events.length
    let t2 ← IO.monoMsNow
    IO.println s!"n={n} edits={edits} events={ev} nodes={h.nodes.length} edges={h.edges.length} graphEdges={Store.edgeCount s.g} derivItems={d.size} run_ms={t1 - t0} history_ms={t2 - t1}"
    if (mode.splitOn "same").length > 1 then
      match runWith ListGraph 100000000 (Stress.prog n edits) with
      | .ok (_, s') => IO.println s!"same history as ListGraph: {decide (s'.history = h)}"
      | .error msg => IO.println s!"ListGraph: error {msg}"
    if (mode.splitOn "json").length > 1 then
      let j := h.json
      let t3 ← IO.monoMsNow
      IO.println s!"json_bytes={j.length} json_ms={t3 - t2}"
    pure 0

/-! ## adapton-consensus's experiments -/

partial def natList : Value → List Nat
  | .cons (.nat k) t => k :: natList t
  | _ => []

/-- An experiment's value: its outputs, each a list of naturals. -/
partial def outList : Value → List (List Nat)
  | .cons o t => natList o :: outList t
  | _ => []

/-- One `OUT [...]` line per output, as adapton-consensus's drivers print them. -/
def printOutputs (v : Value) : IO Unit :=
  for o in outList v do
    IO.println ("OUT [" ++ ", ".intercalate (o.map toString) ++ "]")

/-- The graphical part of a derivation written to `path` (`Deriv.engineOutlineOnto`), and its rule instances counted
on stderr. -/
def writeDerivation (d : Deriv) (path : String) : IO Unit := do
  IO.FS.writeFile path ("\n".intercalate (d.engineOutlineOnto 0 []) ++ "\n")
  let names := d.rules.map fun r => (r.print.splitOn " ").head!
  let counts := names.foldl (fun (m : Std.TreeMap String Nat compare) r => m.insert r ((m.getD r 0) + 1)) {}
  IO.eprintln s!"derivation: {names.length} rule instances, {d.entries.length} entries"
  for (r, c) in counts.toList do IO.eprintln s!"  {r} {c}"

/-- Run an experiment with the tree storage: print its outputs, write its history to `out` and, unless `derivOut` is
empty, the graphical part of its derivation to `derivOut`. -/
def runExperiment (prog : Exp) (out derivOut : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  match runWith TreeGraph 1000000000 prog with
  | .error msg => IO.eprintln s!"error: {msg}"; pure 1
  | .ok (v, s) =>
    IO.eprintln s!"tree storage: run_ms={(← IO.monoMsNow) - t0}"
    printOutputs v
    IO.FS.writeFile out s.history.json
    if derivOut != "" then writeDerivation s.deriv derivOut
    pure 0

/-- adapton-consensus's experiment: `mergesort NAME N K STICKY_ABOVE SEED p,q,... history.json [derivation.txt]`, as
its other drivers take it. Prints one line per force of the output and writes the history. -/
partial def mergesortTo (args : List String) : IO UInt32 := do
  match args with
  | [name, size, k, sticky, seed, removals, out] => mergesortTo [name, size, k, sticky, seed, removals, out, ""]
  | [_name, size, k, sticky, seed, removals, out, derivOut] =>
    let rs := (removals.splitOn ",").filterMap String.toNat?
    let prog := MergeSort.prog size.toNat! k.toNat! sticky.toNat! seed.toNat! rs
    -- (ADAPTON_LEAN_STORE=list runs it with the specification's storage, to compare)
    if (← IO.getEnv "ADAPTON_LEAN_STORE") == some "list" then
      let t0 ← IO.monoMsNow
      match runWith ListGraph 1000000000 prog with
      | .error msg => IO.eprintln s!"error: {msg}"; return 1
      | .ok (v, s) =>
        IO.eprintln s!"list storage: run_ms={(← IO.monoMsNow) - t0}"
        printOutputs v
        IO.FS.writeFile out s.history.json
        return 0
    runExperiment prog out derivOut
  | _ => IO.eprintln "usage: adapton-lean mergesort NAME N K STICKY_ABOVE SEED p,q,... history.json"; pure 2

/-- adapton-consensus's `typecheck` experiment: `typecheck [history] NAME SHAPE N K i:kind,... history.json
[derivation.txt]`, as its OCaml driver (drivers/ocaml/typecheck.ml) takes it. Prints one line per force of the
program's statics and writes the history. -/
partial def typecheckTo (args : List String) : IO UInt32 := do
  match args with
  | "history" :: rest => typecheckTo rest
  | [name, shape, size, k, edits, out] => typecheckTo [name, shape, size, k, edits, out, ""]
  | [_name, shape, size, k, edits, out, derivOut] =>
    let parsed := (edits.splitOn ",").filterMap fun p => match p.splitOn ":" with
      | [i, kind] => i.toNat?.bind fun i => (Typecheck.editExp i kind).map (2 * i, ·)
      | _ => none
    if parsed.length != ((edits.splitOn ",").filter (· != "")).length then
      IO.eprintln s!"typecheck: bad edits {edits}"; return 2
    runExperiment (Typecheck.prog (shape == "large") size.toNat! k.toNat! parsed) out derivOut
  | _ => IO.eprintln "usage: adapton-lean typecheck [history] NAME SHAPE N K i:kind,... history.json [derivation.txt]"; pure 2

/-- adapton-consensus's list-tree experiments: `listtree history NAME MODE N K SEED EDITS history.json
[derivation.txt]`, as its OCaml driver takes them. Prints one line per output (after the first run and after each
repair) and writes the history. -/
partial def listtreeTo (args : List String) : IO UInt32 := do
  match args with
  | "history" :: rest => listtreeTo rest
  | [name, mode, size, k, seed, edits, out] => listtreeTo [name, mode, size, k, seed, edits, out, ""]
  | [_name, mode, size, k, seed, edits, out, derivOut] =>
    let items := (edits.splitOn ",").filter (· != "")
    let parsed := items.filterMap fun e => match e.splitOn ":" with
      | [p, "remove"] => p.toNat?.map (·, none)
      | [p, x] => p.toNat?.bind fun p => x.toNat?.map fun x => (p, some x)
      | _ => none
    if parsed.length != items.length || !(["list", "tree", "sort-list", "sort-tree"].contains mode) then
      IO.eprintln s!"listtree: bad mode {mode} or edits {edits}"; return 2
    let sort := mode.startsWith "sort-"
    runExperiment (ListTree.prog (mode == "tree" || mode == "sort-tree") size.toNat! k.toNat! seed.toNat! parsed sort) out derivOut
  | _ => IO.eprintln "usage: adapton-lean listtree history NAME MODE N K SEED p:remove,p:VALUE,... history.json [derivation.txt]"; pure 2

/-! ## The command line -/

def main (args : List String) : IO UInt32 := do
  match args with
  | "mergesort" :: rest => mergesortTo rest
  | "typecheck" :: rest => typecheckTo rest
  | "listtree" :: rest => listtreeTo rest
  | ["test"] =>
    let mut failed := 0
    for (name, t) in Tests.Compiled.all do
      match t () with
      | .ok true => IO.println s!"ok    {name}"
      | .ok false => IO.println s!"FAIL  {name}"; failed := failed + 1
      | .error msg => IO.println s!"FAIL  {name}: {msg}"; failed := failed + 1
    if failed > 0 then IO.println s!"{failed} failed"; pure 1 else pure 0
  | ["stress", n, edits, mode] =>
    if mode.startsWith "list" then stress ListGraph n.toNat! edits.toNat! mode else stress TreeGraph n.toNat! edits.toNat! mode
  | [cmd, name] =>
    match programs.lookup name with
    | none => IO.eprintln usage; pure 2
    | some e =>
      match run 100000 e with
      | .error msg => IO.eprintln s!"error: {msg}"; pure 1
      | .ok (_, s) =>
        if cmd == "history" then IO.println s.history.json; pure 0
        else if cmd == "derivation" then IO.println ("\n".intercalate (s.deriv.outline "")); pure 0
        else if cmd == "derivation-engine" then IO.println ("\n".intercalate (s.deriv.engineOutlineOnto 0 [])); pure 0
        else IO.eprintln usage; pure 2
  | _ => IO.eprintln usage; pure 2
