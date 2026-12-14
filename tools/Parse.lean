import RzkSource

/-- Inspect the written declaration without elaborating it. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lean --run tools/Parse.lean FILE"; return 2
  try
    let input ← IO.FS.readBinFile path
    match RzkSource.parse input with
    | .ok d =>
      IO.println (repr d)
      return 0
    | .error e =>
      IO.eprintln s!"{path}: byte {e.offset}: {e.message}"
      return 1
  catch e =>
    IO.eprintln s!"{path}: {e}"
    return 2
