import AdaptonLean

open Adapton

def programs : List (String × Exp) :=
  [ ("test_events", Tests.testEventsProg),
    ("test_poke_events", Tests.testPokeEventsProg),
    ("test_poke_signals", Tests.testPokeSignalsProg false),
    ("test_poke_signals_repair", Tests.testPokeSignalsProg true) ]

def usage : String :=
  "usage: adapton-lean (history|derivation) PROGRAM\n  programs: " ++ ", ".intercalate (programs.map (·.1))

def main (args : List String) : IO UInt32 := do
  match args with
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
