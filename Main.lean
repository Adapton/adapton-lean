import AdaptonLean

open Adapton

def programs : List (String × Exp) :=
  [ ("test_events", Tests.testEventsProg),
    ("test_poke_events", Tests.testPokeEventsProg),
    ("test_poke_signals", Tests.testPokeSignalsProg false),
    ("test_poke_signals_repair", Tests.testPokeSignalsProg true) ]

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
    IO.println s!"n={n} edits={edits} events={ev} nodes={h.nodes.length} edges={h.edges.length} graphEdges={Store.edgeCount s.g} derivItems={Stress.derivSize d} run_ms={t1 - t0} history_ms={t2 - t1}"
    if (mode.splitOn "same").length > 1 then
      match runWith ListGraph 100000000 (Stress.prog n edits) with
      | .ok (_, s') => IO.println s!"same history as ListGraph: {decide (s'.history = h)}"
      | .error msg => IO.println s!"ListGraph: error {msg}"
    if (mode.splitOn "json").length > 1 then
      let j := h.json
      let t3 ← IO.monoMsNow
      IO.println s!"json_bytes={j.length} json_ms={t3 - t2}"
    pure 0

def main (args : List String) : IO UInt32 := do
  match args with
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
        else IO.eprintln usage; pure 2
  | _ => IO.eprintln usage; pure 2
