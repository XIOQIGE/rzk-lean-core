import RzkSource.Project
import RzkSource.Functions.PathProject

/-! Native driver for one closed definition or an ordered pair of local modules. -/

private def badInput (path : System.FilePath) (e : RzkSource.Diagnostic) : IO UInt32 := do
  IO.eprintln s!"{path}: byte {e.offset}: {e.message}"
  return 1

private def report (path : System.FilePath) (name level : String) (value height : Nat)
    (profile : String := "provisional J0.1") : IO UInt32 := do
  IO.println s!"{path}: checked {name} ({profile}, {level}={value}, height={height})"
  (← IO.getStdout).flush
  return 0

private def readModule (path : System.FilePath) : IO (Option ByteArray) := do
  try
    return some (← IO.FS.readBinFile path)
  catch e =>
    IO.eprintln s!"{path}: I/O error: {e}"
    return none

private def checkProject (paths : Bool) (path : System.FilePath) (bytes : ByteArray) (value height : Nat) :
    IO UInt32 := do
  match ordered : RzkSource.Project.manifest bytes with
  | .error e => badInput path e
  | .ok modules =>
    let dir := path.parent.getD "."
    let some base ← readModule (dir / modules.source) | return 2
    let some client ← readModule (dir / modules.document) | return 2
    let input : RzkSource.Project.Input := ⟨bytes, modules, ordered, base, client⟩
    if paths then
      match RzkSource.Functions.PathProject.check input value height with
      | .error e => return ← badInput (dir / e.path) e.diagnostic
      | .ok r =>
        let d := r.sources.client.localFile.decl
        let used := s!"{modules.base}.{r.sources.base.decl.name.text}"
        return ← report path s!"{d.name.text} using {used}" d.level.text value height "G0.15"
    match RzkSource.Project.check input value height with
    | .error e => badInput (dir / e.path) e.diagnostic
    | .ok r =>
      let d := r.data.application.decl
      let used := s!"{modules.base}.{r.data.base.decl.name.text}"
      report path s!"{d.name.text} using {used}" d.level.text value height

private inductive Mode where
  | ordinary | project (paths : Bool) | localFile (profile : RzkSource.Functions.Profile)

private def checkPath (path : System.FilePath) (mode : Mode) (value height : Nat) :
    IO UInt32 := do
  try
    let bytes ← IO.FS.readBinFile path
    match mode with
    | .project paths => checkProject paths path bytes value height
    | .ordinary =>
      match RzkSource.checkFile bytes value height with
      | .error e => badInput path e
      | .ok r => report path r.decl.name.text r.decl.level.text value height
    | .localFile profile =>
      match RzkSource.Functions.checkProfile profile bytes value height with
      | .error e => badInput path e
      | .ok r =>
        let version := match profile with
          | .functions => "G0.2"
          | .paths => "G0.15"
        report path r.decl.name.text r.decl.level.text value height version
  catch e =>
    IO.eprintln s!"{path}: I/O error: {e}"
    return 2

private def usage : IO UInt32 := do
  IO.eprintln "usage: rzk-check [--level N --height H] [--project | --functions | --paths | --paths-project] FILE"
  IO.eprintln "N and H are natural numbers (defaults 0 and 2)."
  return 2

private def run (args : List String) (v h : Nat) : IO UInt32 :=
  match args with
  | [path] =>
    if path.startsWith "-" then usage else checkPath path .ordinary v h
  | ["--project", path] =>
    if path.startsWith "-" then usage else checkPath path (.project false) v h
  | ["--paths-project", path] =>
    if path.startsWith "-" then usage else checkPath path (.project true) v h
  | ["--functions", path] =>
    if path.startsWith "-" then usage else checkPath path (.localFile .functions) v h
  | ["--paths", path] =>
    if path.startsWith "-" then usage else checkPath path (.localFile .paths) v h
  | _ => usage

def main (args : List String) : IO UInt32 := do
  match args with
  | "--level" :: n :: "--height" :: h :: rest =>
    let some value := n.toNat? | return ← usage
    let some height := h.toNat? | return ← usage
    run rest value height
  | _ => run args 0 2
