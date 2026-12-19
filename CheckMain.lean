import RzkSource.C1.CLI
import RzkSource.C1.Format
import RzkSource.C1.SelectorExport
import RzkSource.Project
import RzkSource.Functions.PathProject

/-! Native driver for closed definitions, ordered legacy pairs and C1v1 projects. -/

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

private def checkC1Project (path : System.FilePath) (structured : Bool) : IO UInt32 := do
  let some contents ← readModule path | return 2
  match RzkSource.C1.manifest contents with
  | .error e => badInput path e
  | .ok paths =>
    let dir := path.parent.getD "."
    let mut files := #[]
    for name in paths do
      let some bytes ← readModule (dir / name) | return 2
      files := files.push (name, bytes)
    match RzkSource.C1.OrderedProject.check contents files.toList with
    | .error rejection =>
      let e := rejection.source
      let location := if e.path == "<manifest>" then path else dir / e.path
      IO.eprintln s!"{location}: byte {e.diagnostic.offset}: {e.diagnostic.message}"
      return rejection.exitCode
    | .ok p =>
      let dep := p.client.result.dependency.source
      let footprint := p.client.result.evidence.report
      try
        if structured then
          IO.println (RzkSource.C1.OrderedProject.reportJson p).compress
        else
          IO.println s!"{path}: checked {p.client.name} using {dep.modulePath}.{dep.name} (C1v1)"
          IO.println s!"  signature D P w, shape {p.signature.shape}, section {p.signature.parameter}"
          IO.println s!"  {paths.length} files, {footprint.nodes.length} proof nodes, reserve {footprint.reserve}"
        (← IO.getStdout).flush
        return 0
      catch e =>
        IO.eprintln s!"{path}: I/O error: {e}"
        return 2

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
        return ← report path s!"{d.name.text} using {used}" d.level.text value height "G0.16"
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
          | .paths => "G0.16"
        report path r.decl.name.text r.decl.level.text value height version
  catch e =>
    IO.eprintln s!"{path}: I/O error: {e}"
    return 2

-- A sibling temporary file keeps stale or partial data out of the final
-- path. Only remove a temporary file that this invocation created.
private def publish (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  let tmp : System.FilePath := path.toString ++ ".tmp"
  let owned ← IO.mkRef false
  try
    IO.FS.withFile tmp .writeNew fun h => do
      owned.set true
      h.write bytes
      h.flush
    IO.FS.rename tmp path
  catch err =>
    if ← owned.get then IO.FS.removeFile tmp
    throw err

private def selectorExport (source out : System.FilePath) (verify : Bool) : IO UInt32 := do
  try
    let bytes ← IO.FS.readBinFile source
    match RzkSource.C1.Selector.Export.render bytes with
    | .error fault =>
      IO.eprintln s!"{source}: mRsk selector rejected: {fault}"
      return 1
    | .ok code =>
      if ← out.pathExists then
        if (← IO.FS.realPath source) == (← IO.FS.realPath out) then
          IO.eprintln "source and output must be distinct"
          return 2
      if verify then
        if (← IO.FS.readBinFile out) != code.toUTF8 then
          IO.eprintln s!"{out}: stale or modified mRsk export"
          return 1
      else
        publish out code.toUTF8
      IO.println s!"{out}: {if verify then "verified" else "exported"} mRsk selector v1"
      (← IO.getStdout).flush
      return 0
  catch err =>
    IO.eprintln s!"{source} -> {out}: I/O error: {err}"
    return 2

private def formatSource (path : System.FilePath) (style : RzkSource.C1.Format.Style) :
    IO UInt32 := do
  let some bytes ← readModule path | return 2
  match RzkSource.C1.Format.format style bytes (path.toString.endsWith ".mrsk.md") with
  | .error e => badInput path e
  | .ok formatted =>
    try
      let stdout ← IO.getStdout
      stdout.write formatted
      stdout.flush
      return 0
    catch e =>
      IO.eprintln s!"{path}: I/O error: {e}"
      return 2

private def usage : IO UInt32 := do
  IO.eprintln "usage: rzk-check [--level N --height H] [--project | --functions | --paths | --paths-project] FILE"
  IO.eprintln "       rzk-check --c1-project [--report] MANIFEST"
  IO.eprintln "       rzk-check (export-lean | verify-lean) INPUT.mrsk --out OUTPUT.lean"
  IO.eprintln "       rzk-check format (--unicode | --ascii) INPUT.mrsk[.md]"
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
  | ["format", style, path] =>
    if path.startsWith "-" || !(path.endsWith ".mrsk" || path.endsWith ".mrsk.md") then usage
    else match style with
      | "--ascii" => formatSource path .ascii
      | "--unicode" => formatSource path .unicode
      | _ => usage
  | [op, path, "--out", out] =>
    if (op == "export-lean" || op == "verify-lean") &&
        path.endsWith ".mrsk" && out.endsWith ".lean" && !path.startsWith "-" && !out.startsWith "-" then
      selectorExport path out (op == "verify-lean")
    else usage
  | ["--c1-project", "--report", path] =>
    if path.startsWith "-" then usage else checkC1Project path true
  | ["--c1-project", path] =>
    if path.startsWith "-" then usage else checkC1Project path false
  | "--level" :: n :: "--height" :: h :: rest =>
    let some value := n.toNat? | return ← usage
    let some height := h.toNat? | return ← usage
    run rest value height
  | _ => run args 0 2
