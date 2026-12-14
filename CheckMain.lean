import RzkSource.Check

/-! Native driver for one closed, bounded instance of a J0.1 declaration. -/

private def checkPath (path : String) (value height : Nat) : IO UInt32 := do
  try
    let bytes ← IO.FS.readBinFile path
    match RzkSource.checkFile bytes value height with
    | .error e =>
      IO.eprintln s!"{path}: byte {e.offset}: {e.message}"
      return 1
    | .ok r =>
      IO.println s!"{path}: checked {r.decl.name.text} (provisional J0.1, {r.decl.level.text}={value}, height={height})"
      (← IO.getStdout).flush
      return 0
  catch e =>
    IO.eprintln s!"{path}: I/O error: {e}"
    return 2

private def usage : IO UInt32 := do
  IO.eprintln "usage: rzk-check [--level N --height H] FILE"
  IO.eprintln "N and H are natural numbers (defaults 0 and 2)."
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    if path.startsWith "-" then usage else checkPath path 0 2
  | ["--level", n, "--height", h, path] =>
    let some value := n.toNat? | return ← usage
    let some height := h.toNat? | return ← usage
    if path.startsWith "-" then usage else checkPath path value height
  | _ => usage
