import RzkCore.CubeFieldReplay
import RzkCore.IndexedModal
import RzkCore.MixedReplay
import RzkCore.PointReplay
import RzkCore.PathFamily
import RzkCore.OrderedShape
import RzkCore.Named
import RzkCore.TopeFamily
import RzkCore.ShapePointReplay
import RzkCore.ModalApplication
import RzkCore.ModalTransport
import RzkCore.MixedCover
import RzkCore.MixedAdmission
import RzkCore.MixedBottom
import RzkCore.MixedDiscrete

/-!
# Ordinary and modal matches in one declaration prefix

Blocks count backwards within their respective lists. A path family
occupies consecutive slots in source order within its block. A
typed ordinary instance must agree with the entire signature in that
slot. Parameters, scrutinee, motive and typed method implementations
remain local inputs.
The resolved match syntax follows Rzk fbd8b2676c1aeabdad4ec3fc4df8b0948218584a.
Generated names follow the corrected 575d5954 profile of Locked.install.
-/

namespace RzkCore.FullVerify.Ordered

open PointData

variable {L : UniverseLimits}

inductive Error where
  | locked (e : Locked.Error)
  | path (e : Paths.Error)
  | named (e : Named.Error)
  | shape (e : Shapes.Error)
  | topeFamily
  | shapePoints
  | signature | entry | locals | collision
  | pattern (e : Patterns.Error)
  deriving DecidableEq, Repr

/-- All prior blocks, including their generated names, reserve names.
Local implementations are scoped to one match. -/
def fresh (p : Locked.Prefix L) (motive : DeclarationId) (methods : List DeclarationId) :=
  let names := (motive :: methods).map DeclarationId.name
  decide names.Nodup && names.all fun n => !n.isEmpty && !p.env.names.contains n

/-- Ordinary generated entries retain the full source qualification. -/
def key (e : Elimination) : DeclarationId :=
  {e.source with name := (if e.mode = .induction then "ind-" else "rec-") ++ e.source.name}

section

variable {d : Checked L} {P : Parameters d}

structure Accepted (p : Locked.Prefix L) (slot : Nat) (w : Patterns.Prefix P)
    (e : Elimination) (s : Patterns.Match) (out : PointReplay.Report w) : Prop where
  resolved : ∃ annotations, p.data[slot]? = some (d, annotations)
  ordinary : out.ordinary = p.ordinary
  generated : out.entry = e ∧ e = d.data.eliminator w.family.mode
  motive : out.motive = w.familyName
  names : PointReplay.locals w
  available : fresh p out.motive out.methods
  selected : ∃ r : Patterns.Compiled w s, Patterns.compile w s = .ok r ∧
    out.methods = PointReplay.symbols r ∧ out.apply = r.run

def matchAt (p : Locked.Prefix L) (slot : Nat) (w : Patterns.Prefix P)
    (e : Elimination) (s : Patterns.Match) :
    Except Error {report // Accepted p slot w e s report} := do
  match found : p.data[slot]? with
  | none => throw (.locked .missing)
  | some (c, annotations) =>
    if same : c.data = d.data then
      have eq : c = d := by cases c; cases d; cases same; rfl
      if gen : e = d.data.eliminator w.family.mode then
        if names : PointReplay.locals w then
          match compiled : Patterns.compile w s with
          | .error err => throw (.pattern err)
          | .ok r =>
            if ok : fresh p w.familyName (PointReplay.symbols r) then
              return ⟨⟨p.ordinary, e, w.familyName, PointReplay.symbols r, r.run⟩,
                ⟨annotations, eq ▸ found⟩, rfl, ⟨rfl, gen⟩, rfl, names, ok,
                r, compiled, rfl, rfl⟩
            else throw .collision
        else throw .locals
      else throw .entry
    else throw .signature

variable {p : Locked.Prefix L} {w : Patterns.Prefix P} {s : Patterns.Match} {slot : Nat}
  {e : Elimination} {out : PointReplay.Report w}

theorem Accepted.shared (ok : Accepted p slot w e s out) {u : Locked.Use}
    (a : Locked.Applied p u) (atSlot : u.index = slot) :
    a.family = d ∧ u.family = s.owner := by
  obtain ⟨_, found⟩ := ok.resolved
  obtain ⟨r, _⟩ := ok.selected
  rw [← atSlot, a.resolved] at found
  have same := (Prod.mk.inj (Option.some.inj found)).1
  exact ⟨same, by rw [← a.named, same, r.subject.1]⟩

theorem Accepted.reserved (ok : Accepted p slot w e s out) :
    (key out.entry).name ∈ p.env.names := by
  obtain ⟨annotations, found⟩ := ok.resolved
  rw [ok.generated.1, ok.generated.2]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_map.mpr ⟨(d, annotations), List.mem_of_getElem? found, rfl⟩, ?_⟩
  cases w.family.mode <;> by_cases recurs : d.data.recursive <;>
    by_cases single : d.data.points.length = 1 <;>
    simp [key, Signature.eliminator, Signature.names, generatedNames, recurs, single]

theorem Accepted.exact (ok : Accepted p slot w e s out) (id : DeclarationId) :
    id ∈ out.methods ↔ ∃ a ∈ s.arms, Patterns.headId a.body = some id := by
  obtain ⟨r, _, eq, _⟩ := ok.selected
  rw [eq, PointReplay.symbols_iff]

theorem Accepted.compute (ok : Accepted p slot w e s out) (k : Tag d) :
    ∃ (id : DeclarationId) (method : Patterns.Method P w.family.motive k),
      out.methods[k.val]? = some id ∧ w.prior id = some ⟨k, method⟩ ∧
      ∀ (x : Args P k) (ts : PointData.Children P k x),
        out.apply _ (.node k x ts) =
          method x (fun i => ⟨ts i, out.apply _ (ts i)⟩) := by
  obtain ⟨r, _, names, eq⟩ := ok.selected
  refine ⟨_, _, ?_, (r.methods k).lookup, ?_⟩
  · simp [names, PointReplay.symbols, k.isLt]
  · rw [eq]
    exact r.compute k

end

inductive Command (L : UniverseLimits) where
  | declare (b : Locked.Block)
  | use (u : Locked.Use)
  | declareCubes (b : CubeFields.Block)
  | useCubes (u : Locked.Use)
  | declareIndexed (b : IndexedModal.Block)
  | useIndexed (u : IndexedModal.Use)
  | declareShape (b : Shapes.Block)
  | useShape (u : Shapes.Use)
  | useNamed (u : Named.Use)
  | declarePath (b : Paths.Block)
  | declarePaths (b : Paths.Family)
  | usePath (u : Paths.Use)
  | «match» {d : Checked L} {P : Parameters d} (slot : Nat) (w : Patterns.Prefix P)
      (entry : Elimination) (s : Patterns.Match)
  | split (s : Mixed.SourceSplit)
  | bottom (s : Mixed.Bottom)
  | discrete (s : Mixed.DiscreteSplit)
  | consume (a : Modal.Conversion.Application)
  | ascribe (a : Modal.Conversion.Ascription)
  | transport (a : Modal.Conversion.Transport)
  | topeFamily (a : TopeFamily.Application)
  | shapePoints (c : ShapePoints.Comparison)
  /-- Check a guarded comparison with references to the ordinary prefix.
  The local command above continues to require an empty footprint. -/
  | replayPoints (q : ShapePointReplay.Request)
  | splitConv (s : Mixed.ConvertedSplit)
  | cover (s : Mixed.Cover)
  | convert (tel : Modal.Telescope) (t r A : Modal.Tm) (trace : Modal.Conversion.Trace)
  | compare (tel : Modal.Telescope) (t r A : Modal.Tm)

def Command.erase : Command L → Option Mixed.Command
  | .declare b => some (.declare b)
  | .use u => some (.use u)
  | .bottom _ | .discrete _ | .consume _ | .ascribe _ | .transport _ | .topeFamily _ | .shapePoints _ | .replayPoints _
  | .convert .. | .declareShape _ | .useShape _ | .useNamed _ | .declarePaths _ | .declarePath _ | .usePath _
  | .match .. | .declareCubes _ | .useCubes _ | .declareIndexed _ | .useIndexed _ => none
  | .splitConv s => some (.split s.lower)
  | .cover s => some (.split s.lower)
  | .split s => some (.split s.raw)
  | .compare tel t r A => some (.compare tel t r A)

/-- The result of each ordinary match stays indexed by its own motive.
No dynamic cast is needed to evaluate its dependent function. -/
def Reports : List (Command L) → Type
  | [] => Unit
  | .match _ w _ _ :: cs => PointReplay.Report w × Reports cs
  | _ :: cs => Reports cs

inductive Lookup where
  | replayPoints (proofSlots conversionSlots : List Nat) (footprint : DeclarationFootprint)
  | named (source : DeclarationUse)
  | shape (owner : DeclarationId) (deps : List DeclarationUse × List DeclarationUse)
  | path (slot : Nat) (source entry : DeclarationId) (mode : PointData.Mode)
  | indexed (slot : Nat) (family : DeclarationId) (mode : Modal.Mode) (argument : Modal.Tm)
  | cubes (slot : Nat) (family : DeclarationId) (mode : Modal.Mode)
  | modal (slot : Nat) (family : DeclarationId) (mode : Modal.Mode)
  | point (slot : Nat) (entry : Elimination) (motive : DeclarationId)
      (methods : List DeclarationId)
  deriving DecidableEq

def lookups : (cs : List (Command L)) → Reports cs → List Lookup
  | [], _ => []
  | .match i _ _ _ :: cs, rs => .point i rs.1.entry rs.1.motive rs.1.methods :: lookups cs rs.2
  | .use u :: cs, rs => .modal u.index u.family u.mode :: lookups cs rs
  | .useCubes u :: cs, rs => .cubes u.index u.family u.mode :: lookups cs rs
  | .useIndexed u :: cs, rs => .indexed u.index u.family u.mode u.argument :: lookups cs rs
  | .replayPoints q :: cs, rs =>
    .replayPoints q.proofSlots q.conversionSlots q.footprint :: lookups cs rs
  | .useNamed u :: cs, rs => .named u.source :: lookups cs rs
  | .useShape u :: cs, rs => .shape u.request.owner u.dependencies :: lookups cs rs
  | .usePath u :: cs, rs =>
    .path u.index u.step.signature.data.source u.entry u.step.mode :: lookups cs rs
  | .declareShape _ :: cs, rs | .declarePath _ :: cs, rs
  | .declarePaths _ :: cs, rs
  | .declareIndexed _ :: cs, rs | .declareCubes _ :: cs, rs | .declare _ :: cs, rs
  | .bottom _ :: cs, rs | .discrete _ :: cs, rs | .consume _ :: cs, rs | .ascribe _ :: cs, rs | .transport _ :: cs, rs
  | .topeFamily _ :: cs, rs | .shapePoints _ :: cs, rs | .splitConv _ :: cs, rs
  | .cover _ :: cs, rs
  | .convert .. :: cs, rs | .split _ :: cs, rs | .compare .. :: cs, rs => lookups cs rs

def Lookup.modalFamily : Lookup → Option DeclarationId
  | .modal _ family _ => some family
  | .point .. | .cubes .. | .indexed .. | .path .. | .shape .. | .named .. | .replayPoints .. => none

/-- The point slot numbering stays unchanged when other kinds are installed.
Their names still occupy one shared namespace. -/
structure Extra (L : UniverseLimits) where
  cubes : CubeFields.Prefix L
  indexed : IndexedModal.Prefix L
  paths : Paths.Prefix
  shape : Option (Shapes.Entry L)

def Extra.separate (x : Extra L) (names : List String) :=
  CubeFields.separate x.cubes names && IndexedModal.separate x.indexed names &&
    Paths.separate x.paths names && Shapes.separate x.shape names

inductive CheckedAt : Locked.Prefix L → Extra L →
    (cs : List (Command L)) → Reports cs → Prop where
  | nil {p x} : CheckedAt p x [] ()
  | declare {p q} {x : Extra L} {b cs rs} : Locked.install p b = some q →
      x.separate b.signature.names → CheckedAt q x cs rs →
      CheckedAt p x (.declare b :: cs) rs
  | use {p} {x : Extra L} {u cs rs} : Locked.Applied p u → CheckedAt p x cs rs →
      CheckedAt p x (.use u :: cs) rs
  | declareShape {p} {x : Extra L} {next b cs rs} : Shapes.install p x.shape b = .ok next →
      x.separate RealizedShape.names → CheckedAt p {x with shape := some next} cs rs →
      CheckedAt p x (.declareShape b :: cs) rs
  | useNamed {p : Locked.Prefix L} {x : Extra L} {u cs rs} :
      Named.Applied L p.ordinary u → CheckedAt p x cs rs →
      CheckedAt p x (.useNamed u :: cs) rs
  | useShape {p : Locked.Prefix L} {x : Extra L} {u cs rs} :
      Shapes.Applied p.ordinary x.shape u → CheckedAt p x cs rs →
      CheckedAt p x (.useShape u :: cs) rs
  | declarePath {p} {x : Extra L} {next b cs rs} : Paths.install p x.paths b = some next →
      x.separate b.signature.names → CheckedAt p {x with paths := next} cs rs →
      CheckedAt p x (.declarePath b :: cs) rs
  | declarePaths {p} {x : Extra L} {next b cs rs} : Paths.Family.install p x.paths b = some next →
      x.separate b.names → CheckedAt p {x with paths := next} cs rs →
      CheckedAt p x (.declarePaths b :: cs) rs
  | usePath {p} {x : Extra L} {u cs rs} : Paths.Applied L x.paths u → CheckedAt p x cs rs →
      CheckedAt p x (.usePath u :: cs) rs
  | declareCubes {p} {x : Extra L} {next b cs rs} : CubeFields.install p x.cubes b = some next →
      x.separate b.names → CheckedAt p {x with cubes := next} cs rs →
      CheckedAt p x (.declareCubes b :: cs) rs
  | useCubes {p} {x : Extra L} {u cs rs} : CubeFields.Applied x.cubes u → CheckedAt p x cs rs →
      CheckedAt p x (.useCubes u :: cs) rs
  | declareIndexed {p} {x : Extra L} {next b cs rs} : IndexedModal.install p x.indexed b = some next →
      x.separate b.names → CheckedAt p {x with indexed := next} cs rs →
      CheckedAt p x (.declareIndexed b :: cs) rs
  | useIndexed {p} {x : Extra L} {u cs rs} : IndexedModal.Applied x.indexed u → CheckedAt p x cs rs →
      CheckedAt p x (.useIndexed u :: cs) rs
  | «match» {p} {x : Extra L} {i d} {P : Parameters d} {w : Patterns.Prefix P} {e s r cs rs} :
      Accepted p i w e s r → x.separate ((r.motive :: r.methods).map DeclarationId.name) →
      CheckedAt p x cs rs → CheckedAt p x (.match i w e s :: cs) (r, rs)
  | split {p} {x : Extra L} {s cs rs} : Mixed.SourceSplit.Valid L.height s → CheckedAt p x cs rs →
      CheckedAt p x (.split s :: cs) rs
  | bottom {p} {x : Extra L} {s : Mixed.Bottom} {cs rs} :
      Mixed.Bottom.Valid L.height s → CheckedAt p x cs rs → CheckedAt p x (.bottom s :: cs) rs
  | discrete {p} {x : Extra L} {s : Mixed.DiscreteSplit} {cs rs} :
      Mixed.DiscreteSplit.Valid L.height s → CheckedAt p x cs rs → CheckedAt p x (.discrete s :: cs) rs
  | consume {p} {x : Extra L} {a : Modal.Conversion.Application} {cs rs} :
      a.Valid L.height → CheckedAt p x cs rs → CheckedAt p x (.consume a :: cs) rs
  | ascribe {p} {x : Extra L} {a : Modal.Conversion.Ascription} {cs rs} :
      a.Valid L.height → CheckedAt p x cs rs → CheckedAt p x (.ascribe a :: cs) rs
  | transport {p} {x : Extra L} {a : Modal.Conversion.Transport} {cs rs} :
      a.Valid L.height → CheckedAt p x cs rs → CheckedAt p x (.transport a :: cs) rs
  | topeFamily {p} {x : Extra L} {a : TopeFamily.Application} {cs rs} :
      TopeFamily.Application.Valid L a → CheckedAt p x cs rs → CheckedAt p x (.topeFamily a :: cs) rs
  | shapePoints {p} {x : Extra L} {a : ShapePoints.Comparison} {cs rs} :
      a.Valid L → CheckedAt p x cs rs → CheckedAt p x (.shapePoints a :: cs) rs
  | replayPoints {p : Locked.Prefix L} {x : Extra L} {q : ShapePointReplay.Request} {cs rs} :
      (∃ out, ShapePointReplay.run (Shapes.values L) L.height p.ordinary [] q = some out) →
      CheckedAt p x cs rs → CheckedAt p x (.replayPoints q :: cs) rs
  | splitConv {p} {x : Extra L} {s cs rs} : Mixed.ConvertedSplit.Valid L.height s →
      CheckedAt p x cs rs → CheckedAt p x (.splitConv s :: cs) rs
  | cover {p} {x : Extra L} {s cs rs} : Mixed.Cover.Valid L.height s →
      CheckedAt p x cs rs → CheckedAt p x (.cover s :: cs) rs
  | convert {p} {x : Extra L} {tel t r A trace cs rs} :
      Modal.Conversion.verify L.height tel t r A trace = true → CheckedAt p x cs rs →
      CheckedAt p x (.convert tel t r A trace :: cs) rs
  | compare {p} {x : Extra L} {tel t r A cs rs} : Locked.compareAt L.height tel t r A →
      CheckedAt p x cs rs → CheckedAt p x (.compare tel t r A :: cs) rs

abbrev WithCubes (p : Locked.Prefix L) (cubes : CubeFields.Prefix L) := CheckedAt p ⟨cubes, [], [], none⟩

abbrev OrderedAt (p : Locked.Prefix L) := WithCubes p []

variable {p : Locked.Prefix L} {cs : List (Command L)} {rs : Reports cs}

/-- A successful joint check expands to a declaration followed by one
ordinary lookup per path. All other namespaces are checked here. The
joint check also requires a common local interpretation, whereas separate
uses in an arbitrary stream can instantiate a family differently. -/
theorem checkedFamily {x : Extra L} {b : Paths.Family} {next} {us : List Paths.Use}
    (ok : Paths.Family.applyAll p x.paths b us = some next)
    (fresh : x.separate b.names) (tail : CheckedAt p {x with paths := next} cs rs) :
    ∃ report, CheckedAt p x (.declarePaths b :: us.map Command.usePath ++ cs) report ∧
      lookups _ report = us.map (fun u =>
        .path u.index u.step.signature.data.source u.entry u.step.mode) ++ lookups cs rs := by
  have h := Paths.Family.applyAll_sound ok
  have install : Paths.Family.install p x.paths b = some next := by
    unfold Paths.Family.applyAll at ok
    split at ok
    · rename_i e
      split at ok
      · cases ok
        exact e
      · contradiction
    · contradiction
  suffices aux : ∀ vs : List Paths.Use, (∀ v ∈ vs, Paths.Applied L next v) →
      ∃ report, CheckedAt p {x with paths := next} (vs.map Command.usePath ++ cs) report ∧
        lookups _ report = vs.map (fun v =>
          .path v.index v.step.signature.data.source v.entry v.step.mode) ++ lookups cs rs by
    obtain ⟨r, checked, deps⟩ := aux us h.applied
    exact ⟨r, .declarePaths install fresh checked, deps⟩
  intro vs
  induction vs with
  | nil => exact fun _ => ⟨rs, tail, rfl⟩
  | cons u vs ih =>
    intro valid
    obtain ⟨r, checked, deps⟩ := ih (fun v hv => valid v (.tail u hv))
    exact ⟨r, .usePath (valid u (.head _)) checked, congrArg (List.cons _) deps⟩

/-- Removing ordinary matches and commands outside Locked leaves the modal point lookups
of the remaining commands, including repeated uses. -/
theorem modalDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.modalFamily =
      (cs.filterMap Command.erase).filterMap Mixed.Command.dependency := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | use u => exact congrArg (List.cons u.family) (ih rs)
    | declare | declareCubes | useCubes | declareIndexed | useIndexed | declarePaths | declarePath | usePath
    | declareShape | useShape | useNamed | split | compare | convert | bottom | discrete | consume | ascribe | transport
    | topeFamily | shapePoints | replayPoints | splitConv | cover => exact ih rs

abbrev CubeUse := Nat × DeclarationId × Modal.Mode

def Lookup.cubeUse : Lookup → Option CubeUse
  | .cubes slot family mode => some (slot, family, mode)
  | _ => none

def Command.cubeUse : Command L → Option CubeUse
  | .useCubes u => some (u.index, u.family, u.mode)
  | _ => none

/-- The projection to point commands does not account for cube lookups.
Record those separately in their original order, including the mode. -/
theorem cubeDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.cubeUse = cs.filterMap Command.cubeUse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | useCubes u => exact congrArg (List.cons (u.index, u.family, u.mode)) (ih rs)
    | declare | declareCubes | use | declareIndexed | useIndexed | declarePaths | declarePath | usePath
    | declareShape | useShape | useNamed | split | compare | convert | bottom | discrete | consume | ascribe | transport
    | topeFamily | shapePoints | replayPoints | splitConv | cover => exact ih rs

abbrev IndexedUse := Nat × DeclarationId × Modal.Mode × Modal.Tm

def Lookup.indexedUse : Lookup → Option IndexedUse
  | .indexed slot family mode arg => some (slot, family, mode, arg)
  | _ => none

def Command.indexedUse : Command L → Option IndexedUse
  | .useIndexed u => some (u.index, u.family, u.mode, u.argument)
  | _ => none

theorem indexedDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.indexedUse = cs.filterMap Command.indexedUse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | useIndexed u => exact congrArg (List.cons (u.index, u.family, u.mode, u.argument)) (ih rs)
    | declare | use | declareCubes | useCubes | declareIndexed | declarePaths | declarePath | usePath
    | declareShape | useShape | useNamed | split | compare | convert | bottom | discrete | consume | ascribe | transport
    | topeFamily | shapePoints | replayPoints | splitConv | cover => exact ih rs

abbrev PathUse := Nat × DeclarationId × DeclarationId × PointData.Mode

def Lookup.pathUse : Lookup → Option PathUse
  | .path slot family entry mode => some (slot, family, entry, mode)
  | _ => none

def Command.pathUse : Command L → Option PathUse
  | .usePath u => some (u.index, u.step.signature.data.source, u.entry, u.step.mode)
  | _ => none

theorem pathDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.pathUse = cs.filterMap Command.pathUse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | usePath u =>
      exact congrArg (List.cons (u.index, u.step.signature.data.source, u.entry, u.step.mode)) (ih rs)
    | declare | use | declareCubes | useCubes | declareIndexed | useIndexed
    | declarePaths | declarePath
    | declareShape | useShape | useNamed | split | compare | convert | bottom | discrete | consume | ascribe | transport
    | topeFamily | shapePoints | replayPoints | splitConv | cover => exact ih rs

abbrev ShapeUse := DeclarationId × List DeclarationUse × List DeclarationUse

def Lookup.namedUse : Lookup → Option DeclarationUse
  | .named source => some source
  | _ => none

def Command.namedUse : Command L → Option DeclarationUse
  | .useNamed u => some u.source
  | _ => none

theorem namedDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.namedUse = cs.filterMap Command.namedUse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | useNamed u => exact congrArg (List.cons u.source) (ih rs)
    | declare | use | declareCubes | useCubes | declareIndexed | useIndexed
    | declarePaths | declarePath | usePath | declareShape | useShape | split | compare | convert | bottom | discrete | consume | ascribe | transport
    | topeFamily | shapePoints | replayPoints | splitConv | cover => exact ih rs

def Lookup.shapeUse : Lookup → Option ShapeUse
  | .shape owner deps => some (owner, deps)
  | _ => none

def Command.shapeUse : Command L → Option ShapeUse
  | .useShape u => some (u.request.owner, u.dependencies)
  | _ => none

theorem shapeDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.shapeUse = cs.filterMap Command.shapeUse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | useShape u => exact congrArg (List.cons (u.request.owner, u.dependencies)) (ih rs)
    | declare | use | declareCubes | useCubes | declareIndexed | useIndexed
    | declarePaths | declarePath | usePath | declareShape | useNamed | split | compare | convert | bottom | discrete | consume | ascribe | transport
    | topeFamily | shapePoints | replayPoints | splitConv | cover => exact ih rs

/-- Ordinary declarations precede this command stream. Installing a data
block can change the local data prefix, but preserves its ordinary part. -/
theorem CheckedAt.replayed {x} (ok : CheckedAt p x cs rs) (q : ShapePointReplay.Request)
    (mem : Command.replayPoints q ∈ cs) :
    ∃ out, ShapePointReplay.run (Shapes.values L) L.height p.ordinary [] q = some out ∧
      out.footprint = q.footprint := by
  induction ok with
  | nil => cases mem
  | declare h _ _ ih =>
    obtain ⟨_, _, _, _, rfl, _⟩ := Locked.installed h
    exact ih (by simpa using mem)
  | replayPoints accepted _ ih =>
    simp only [List.mem_cons, Command.replayPoints.injEq] at mem
    rcases mem with rfl | tail
    · obtain ⟨out, h⟩ := accepted
      exact ⟨out, h, ShapePointReplay.run_exact h⟩
    · exact ih tail
  | use _ _ ih | «match» _ _ _ ih | compare _ _ ih | convert _ _ ih | split _ _ ih
  | bottom _ _ ih | discrete _ _ ih | consume _ _ ih | ascribe _ _ ih | transport _ _ ih
  | topeFamily _ _ ih | shapePoints _ _ ih | splitConv _ _ ih | cover _ _ ih
  | declareCubes _ _ _ ih | useCubes _ _ ih | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useNamed _ _ ih | useShape _ _ ih
  | declarePaths _ _ _ ih | declarePath _ _ _ ih | usePath _ _ ih =>
    exact ih (by simpa using mem)

abbrev PointAudit := List Nat × List Nat × DeclarationFootprint

def Lookup.pointAudit : Lookup → Option PointAudit
  | .replayPoints ps cs fp => some (ps, cs, fp)
  | _ => none

def Command.pointRequest : Command L → Option ShapePointReplay.Request
  | .replayPoints q => some q
  | _ => none

/-- Read the actual footprint produced by replay at the given prefix. -/
def pointAuditAt (L : UniverseLimits) (ds : List CheckedDeclaration)
    (q : ShapePointReplay.Request) : Option PointAudit :=
  (ShapePointReplay.run (Shapes.values L) L.height ds [] q).map fun out =>
    (q.proofSlots, q.conversionSlots, out.footprint)

/-- Every audit entry comes from a successful replay. Keeping one entry
per command preserves order, repeated uses and both dependency ledgers. -/
theorem CheckedAt.pointDependencies {x} (ok : CheckedAt p x cs rs) :
    (cs.filterMap Command.pointRequest).map (pointAuditAt L p.ordinary) =
      ((lookups cs rs).filterMap Lookup.pointAudit).map some := by
  induction ok with
  | nil => rfl
  | declare h _ _ ih =>
    obtain ⟨_, _, _, _, rfl, _⟩ := Locked.installed h
    exact ih
  | @replayPoints p _ q cs rs accepted _ ih =>
    obtain ⟨out, h⟩ := accepted
    change pointAuditAt L p.ordinary q :: _ =
      some (q.proofSlots, q.conversionSlots, q.footprint) :: _
    rw [pointAuditAt, h, Option.map_some, ShapePointReplay.run_exact h]
    exact congrArg (List.cons _) ih
  | use _ _ ih | «match» _ _ _ ih | compare _ _ ih | convert _ _ ih | split _ _ ih
  | bottom _ _ ih | discrete _ _ ih | consume _ _ ih | ascribe _ _ ih | transport _ _ ih
  | topeFamily _ _ ih | shapePoints _ _ ih | splitConv _ _ ih | cover _ _ ih
  | declareCubes _ _ _ ih | useCubes _ _ ih | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useNamed _ _ ih | useShape _ _ ih
  | declarePaths _ _ _ ih | declarePath _ _ _ ih | usePath _ _ ih => exact ih

theorem CheckedAt.namedTerms {x} (ok : CheckedAt p x cs rs)
    (history : ∀ d ∈ p.ordinary, Proven d) (u : Named.Use) (mem : Command.useNamed u ∈ cs) :
    Derivable (Shapes.bounds L) u.source.expected ∧ Named.Valid L.height u := by
  induction ok with
  | nil => cases mem
  | declare h _ _ ih =>
    obtain ⟨_, _, _, _, rfl, _⟩ := Locked.installed h
    exact ih history (by simpa using mem)
  | use _ _ ih | «match» _ _ _ ih | compare _ _ ih | convert _ _ ih | split _ _ ih
  | bottom _ _ ih | discrete _ _ ih | consume _ _ ih | ascribe _ _ ih | transport _ _ ih
  | topeFamily _ _ ih | shapePoints _ _ ih | replayPoints _ _ ih | splitConv _ _ ih | cover _ _ ih
  | declareCubes _ _ _ ih | useCubes _ _ ih
  | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useShape _ _ ih | declarePaths _ _ _ ih | declarePath _ _ _ ih | usePath _ _ ih =>
    exact ih history (by simpa using mem)
  | useNamed a _ ih =>
    simp only [List.mem_cons, Command.useNamed.injEq] at mem
    rcases mem with rfl | tail
    · exact a.sound history
    · exact ih history tail

theorem CheckedAt.shapeTerms {x} (ok : CheckedAt p x cs rs)
    (history : ∀ d ∈ p.ordinary, Proven d) (u : Shapes.Use) (mem : Command.useShape u ∈ cs) :
    Derivable (Shapes.bounds L) u.goal := by
  induction ok with
  | nil => cases mem
  | declare h _ _ ih =>
    obtain ⟨_, _, _, _, rfl, _⟩ := Locked.installed h
    exact ih history (by simpa using mem)
  | use _ _ ih | «match» _ _ _ ih | compare _ _ ih | convert _ _ ih | split _ _ ih
  | bottom _ _ ih | discrete _ _ ih | consume _ _ ih | ascribe _ _ ih | transport _ _ ih
  | topeFamily _ _ ih | shapePoints _ _ ih | replayPoints _ _ ih | splitConv _ _ ih | cover _ _ ih
  | declareCubes _ _ _ ih | useCubes _ _ ih
  | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useNamed _ _ ih | declarePaths _ _ _ ih | declarePath _ _ _ ih | usePath _ _ ih =>
    exact ih history (by simpa using mem)
  | useShape a _ ih =>
    simp only [List.mem_cons, Command.useShape.injEq] at mem
    rcases mem with rfl | tail
    · exact a.typed history
    · exact ih history tail

/-- Every submitted witness in an accepted stream inhabits the specialized law. -/
theorem CheckedAt.pathTerms {x} (ok : CheckedAt p x cs rs) (u : Paths.Use)
    (mem : Command.usePath u ∈ cs) :
    Derivable L (.isType u.ctx u.target .zero) ∧ Derivable L (.hasType u.ctx u.term u.target) := by
  induction ok with
  | nil => cases mem
  | declare _ _ _ ih | use _ _ ih | «match» _ _ _ ih | compare _ _ ih | convert _ _ ih | split _ _ ih
  | bottom _ _ ih | discrete _ _ ih | consume _ _ ih | ascribe _ _ ih | transport _ _ ih
  | topeFamily _ _ ih | shapePoints _ _ ih | replayPoints _ _ ih | splitConv _ _ ih | cover _ _ ih
  | declareCubes _ _ _ ih | useCubes _ _ ih
  | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useNamed _ _ ih | useShape _ _ ih
  | declarePaths _ _ _ ih | declarePath _ _ _ ih => exact ih (by simpa using mem)
  | usePath a _ ih =>
    simp only [List.mem_cons, Command.usePath.injEq] at mem
    rcases mem with rfl | tail
    · exact a.derivable
    · exact ih tail

/-- Erase ordinary matches and commands outside Locked. Every modal point lookup retains its
position in the installed prefix, including after earlier uses. -/
theorem CheckedAt.project {x} (ok : CheckedAt p x cs rs) :
    Locked.Checked p ((cs.filterMap Command.erase).map Mixed.Command.lower)
      ((lookups cs rs).filterMap Lookup.modalFamily) := by
  induction ok with
  | nil => exact .nil
  | declare h _ _ ih => exact .declare h ih
  | use h _ ih => exact .use h ih
  | «match» _ _ _ ih | declareCubes _ _ _ ih | useCubes _ _ ih
  | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useNamed _ _ ih | useShape _ _ ih
  | declarePaths _ _ _ ih | declarePath _ _ _ ih | usePath _ _ ih => exact ih
  | split h _ ih | splitConv h _ ih | cover h _ ih =>
    obtain ⟨_, valid⟩ := h.guards.checked
    exact .split valid ih
  | bottom _ _ ih | discrete _ _ ih | consume _ _ ih | ascribe _ _ ih | transport _ _ ih
  | topeFamily _ _ ih | shapePoints _ _ ih | replayPoints _ _ ih | convert _ _ ih => exact ih
  | compare h _ ih =>
    obtain ⟨_, context, cmp, left, right, bound⟩ := Locked.compare_sound h
    exact .compare context cmp left right bound ih

/-- The locked projection keeps the guard checks. The source commands
retain admission of the original faces and any conversion evidence. -/
def Command.localValid : Command L → Prop
  | .split s => Mixed.SourceSplit.Valid L.height s
  | .splitConv s => Mixed.ConvertedSplit.Valid L.height s
  | .cover s => Mixed.Cover.Valid L.height s
  | .bottom s => Mixed.Bottom.Valid L.height s
  | .discrete s => Mixed.DiscreteSplit.Valid L.height s
  | .consume a => a.Valid L.height
  | .ascribe a => a.Valid L.height
  | .transport a => a.Valid L.height
  | .topeFamily a => TopeFamily.Application.Valid L a
  | .shapePoints a => a.Valid L
  | .convert tel t r A trace =>
    ∃ Γ, Locked.ContextAt L.height tel Γ ∧ Modal.Conversion.Bounded L.height Γ t r A trace
  | _ => True

theorem CheckedAt.localValid {x} (ok : CheckedAt p x cs rs) :
    ∀ c ∈ cs, Command.localValid c := by
  induction ok with
  | nil => simp
  | declare _ _ _ ih | use _ _ ih | «match» _ _ _ ih | compare _ _ ih | replayPoints _ _ ih
  | declareCubes _ _ _ ih | useCubes _ _ ih
  | declareIndexed _ _ _ ih | useIndexed _ _ ih
  | declareShape _ _ _ ih | useNamed _ _ ih | useShape _ _ ih
  | declarePaths _ _ _ ih | declarePath _ _ _ ih | usePath _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨trivial, ih⟩
  | split h _ ih | splitConv h _ ih | cover h _ ih
  | bottom h _ ih | discrete h _ ih | consume h _ ih | ascribe h _ ih | transport h _ ih
  | topeFamily h _ ih | shapePoints h _ ih =>
    exact List.forall_mem_cons.mpr ⟨h, ih⟩
  | convert h _ ih =>
    exact List.forall_mem_cons.mpr ⟨Modal.Conversion.verify_sound h, ih⟩

theorem CheckedAt.bottoms {x} (ok : CheckedAt p x cs rs) {s : Mixed.Bottom}
    (mem : Command.bottom s ∈ cs) : Mixed.Bottom.Valid L.height s :=
  ok.localValid _ mem

theorem CheckedAt.discretes {x} (ok : CheckedAt p x cs rs) {s : Mixed.DiscreteSplit}
    (mem : Command.discrete s ∈ cs) : Mixed.DiscreteSplit.Valid L.height s :=
  ok.localValid _ mem

theorem CheckedAt.transports {x} (ok : CheckedAt p x cs rs) {a : Modal.Conversion.Transport}
    (mem : Command.transport a ∈ cs) : a.Valid L.height :=
  ok.localValid _ mem

theorem CheckedAt.topeFamilies {x} (ok : CheckedAt p x cs rs) {a : TopeFamily.Application}
    (mem : Command.topeFamily a ∈ cs) : TopeFamily.Application.Valid L a :=
  ok.localValid _ mem

theorem CheckedAt.shapePointChecks {x} (ok : CheckedAt p x cs rs) {a : ShapePoints.Comparison}
    (mem : Command.shapePoints a ∈ cs) : a.Valid L :=
  ok.localValid _ mem

theorem CheckedAt.conversions {x} (ok : CheckedAt p x cs rs)
    {tel t r A trace} (mem : Command.convert tel t r A trace ∈ cs) :
    ∃ Γ, Locked.ContextAt L.height tel Γ ∧ Modal.Conversion.Bounded L.height Γ t r A trace :=
  ok.localValid _ mem

theorem CheckedAt.splits {x} (ok : CheckedAt p x cs rs) (a : Mixed.SourceSplit)
    (mem : Command.split a ∈ cs) : Mixed.SourceSplit.Valid L.height a := ok.localValid _ mem

theorem WithCubes.project {cubes} (ok : WithCubes p cubes cs rs) :
    Locked.Checked p ((cs.filterMap Command.erase).map Mixed.Command.lower)
      ((lookups cs rs).filterMap Lookup.modalFamily) := CheckedAt.project ok

theorem WithCubes.splits {cubes} (ok : WithCubes p cubes cs rs) (a : Mixed.SourceSplit)
    (mem : Command.split a ∈ cs) : Mixed.SourceSplit.Valid L.height a := CheckedAt.splits ok a mem

theorem OrderedAt.project (ok : OrderedAt p cs rs) :
    Locked.Checked p ((cs.filterMap Command.erase).map Mixed.Command.lower)
      ((lookups cs rs).filterMap Lookup.modalFamily) := WithCubes.project ok

theorem OrderedAt.splits (ok : OrderedAt p cs rs) (a : Mixed.SourceSplit)
    (mem : Command.split a ∈ cs) : Mixed.SourceSplit.Valid L.height a := WithCubes.splits ok a mem

def executeAt (p : Locked.Prefix L) (x : Extra L) :
    (cs : List (Command L)) → Except Error {rs // CheckedAt p x cs rs}
  | [] => .ok ⟨(), .nil⟩
  | .declare b :: cs => do
    match ok : Locked.install p b with
    | none => throw (.locked .invalidBlock)
    | some q =>
      if sep : x.separate b.signature.names then
        let tail ← executeAt q x cs
        return ⟨tail.val, .declare ok sep tail.property⟩
      else throw .collision
  | .declareShape b :: cs => do
    match ok : Shapes.install p x.shape b with
    | .error e => throw (.shape e)
    | .ok next =>
      if sep : x.separate RealizedShape.names then
        let tail ← executeAt p {x with shape := some next} cs
        return ⟨tail.val, .declareShape ok sep tail.property⟩
      else throw .collision
  | .useNamed u :: cs => do
    let a ← (Named.applyAt L p.ordinary u).mapError Error.named
    let tail ← executeAt p x cs
    return ⟨tail.val, .useNamed a.down tail.property⟩
  | .useShape u :: cs => do
    let a ← (Shapes.applyAt p.ordinary x.shape u).mapError Error.shape
    let tail ← executeAt p x cs
    return ⟨tail.val, .useShape a.down tail.property⟩
  | .declarePath b :: cs => do
    match ok : Paths.install p x.paths b with
    | none => throw (.locked .invalidBlock)
    | some next =>
      if sep : x.separate b.signature.names then
        let tail ← executeAt p {x with paths := next} cs
        return ⟨tail.val, .declarePath ok sep tail.property⟩
      else throw .collision
  | .declarePaths b :: cs => do
    match ok : Paths.Family.install p x.paths b with
    | none => throw (.locked .invalidBlock)
    | some next =>
      if sep : x.separate b.names then
        let tail ← executeAt p {x with paths := next} cs
        return ⟨tail.val, .declarePaths ok sep tail.property⟩
      else throw .collision
  | .usePath u :: cs => do
    let a ← (Paths.applyAt L x.paths u).mapError Error.path
    let tail ← executeAt p x cs
    return ⟨tail.val, .usePath a.down tail.property⟩
  | .declareCubes b :: cs => do
    match ok : CubeFields.install p x.cubes b with
    | none => throw (.locked .invalidBlock)
    | some next =>
      if sep : x.separate b.names then
        let tail ← executeAt p {x with cubes := next} cs
        return ⟨tail.val, .declareCubes ok sep tail.property⟩
      else throw .collision
  | .declareIndexed b :: cs => do
    match ok : IndexedModal.install p x.indexed b with
    | none => throw (.locked .invalidBlock)
    | some next =>
      if sep : x.separate b.names then
        let tail ← executeAt p {x with indexed := next} cs
        return ⟨tail.val, .declareIndexed ok sep tail.property⟩
      else throw .collision
  | .useIndexed u :: cs => do
    let a ← (IndexedModal.applyAt x.indexed u).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .useIndexed a tail.property⟩
  | .useCubes u :: cs => do
    let a ← (CubeFields.applyAt x.cubes u).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .useCubes a tail.property⟩
  | .use u :: cs => do
    let a ← (Locked.applyAt p u).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .use a tail.property⟩
  | .match i w e s :: cs => do
    let a ← matchAt p i w e s
    if sep : x.separate ((a.val.motive :: a.val.methods).map DeclarationId.name) then
      let tail ← executeAt p x cs
      return ⟨(a.val, tail.val), .match a.property sep tail.property⟩
    else throw .collision
  | .split s :: cs => do
    let a ← (Mixed.SourceSplit.verify L.height s).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .split a.down tail.property⟩
  | .bottom s :: cs => do
    let proof ← (Mixed.Bottom.verify L.height s).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .bottom proof.down tail.property⟩
  | .discrete s :: cs => do
    let proof ← (Mixed.DiscreteSplit.verify L.height s).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .discrete proof.down tail.property⟩
  | .consume a :: cs => do
    if ok : a.verify L.height then
      let tail ← executeAt p x cs
      return ⟨tail.val, .consume (Modal.Conversion.Application.verify_sound ok) tail.property⟩
    else throw (.locked .comparison)
  | .ascribe a :: cs => do
    if ok : a.verify L.height then
      let tail ← executeAt p x cs
      return ⟨tail.val, .ascribe (Modal.Conversion.Ascription.verify_sound ok) tail.property⟩
    else throw (.locked .comparison)
  | .topeFamily a :: cs => do
    if ok : TopeFamily.Application.verify L a then
      let tail ← executeAt p x cs
      return ⟨tail.val, .topeFamily (TopeFamily.Application.verify_sound ok) tail.property⟩
    else throw .topeFamily
  | .replayPoints q :: cs => do
    match ok : ShapePointReplay.run (Shapes.values L) L.height p.ordinary [] q with
    | none => throw .shapePoints
    | some out =>
      let tail ← executeAt p x cs
      return ⟨tail.val, .replayPoints ⟨out, ok⟩ tail.property⟩
  | .shapePoints a :: cs => do
    if ok : a.verify L then
      let tail ← executeAt p x cs
      return ⟨tail.val, .shapePoints (ShapePoints.Comparison.verify_sound ok) tail.property⟩
    else throw .shapePoints
  | .transport a :: cs => do
    if ok : a.verify L.height then
      let tail ← executeAt p x cs
      return ⟨tail.val, .transport (Modal.Conversion.Transport.verify_sound ok) tail.property⟩
    else throw (.locked .comparison)
  | .splitConv s :: cs => do
    let checked ← (Mixed.ConvertedSplit.verify L.height s).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .splitConv checked.down tail.property⟩
  | .cover s :: cs => do
    let checked ← (Mixed.Cover.verify L.height s).mapError Error.locked
    let tail ← executeAt p x cs
    return ⟨tail.val, .cover checked.down tail.property⟩
  | .convert tel t r A trace :: cs => do
    if ok : Modal.Conversion.verify L.height tel t r A trace then
      let tail ← executeAt p x cs
      return ⟨tail.val, .convert ok tail.property⟩
    else throw (.locked .comparison)
  | .compare tel t r A :: cs => do
    if ok : Locked.compareAt L.height tel t r A then
      let tail ← executeAt p x cs
      return ⟨tail.val, .compare ok tail.property⟩
    else throw (.locked .comparison)

def executeWith (p : Locked.Prefix L) (cubes : CubeFields.Prefix L) (cs : List (Command L)) :
    Except Error {rs // WithCubes p cubes cs rs} := executeAt p ⟨cubes, [], [], none⟩ cs

def execute (p : Locked.Prefix L) (cs : List (Command L)) :
    Except Error {rs // OrderedAt p cs rs} := executeWith p [] cs

structure Sound (inputs : PointReplay.History) (cs : List (Command L))
    (ds : List CheckedDeclaration) (rs : Reports cs) : Prop where
  initial : FullVerify.run [] inputs = some ds
  history : CheckedHistory FullVerify.Valid [] ds
  proven : ∀ d ∈ ds, ReportsValid [] ds d ∧ Proven d
  ordered : OrderedAt ⟨ds, []⟩ cs rs

def run (inputs : PointReplay.History) (cs : List (Command L)) :
    Except Error (List CheckedDeclaration × Reports cs) :=
  match FullVerify.run [] inputs with
  | none => .error (.locked .ordinary)
  | some ds => (execute ⟨ds, []⟩ cs).map (fun r => (ds, r.val))

theorem run_sound {inputs ds} (ok : run inputs cs = .ok (ds, rs)) : Sound inputs cs ds rs := by
  unfold run at ok
  cases e : FullVerify.run [] inputs with
  | none => rw [e] at ok; cases ok
  | some history =>
    simp only [e] at ok
    cases f : execute ⟨history, []⟩ cs with
    | error => rw [f] at ok; cases ok
    | ok result =>
      rw [f] at ok
      cases ok
      have valid := FullVerify.run_sound e
      exact ⟨e, valid.1, fun d hd => ⟨valid.2 d hd, closed_sound e d hd⟩, result.property⟩

theorem Sound.namedTerms {inputs ds} (ok : Sound inputs cs ds rs)
    (u : Named.Use) (mem : Command.useNamed u ∈ cs) :
    Derivable (Shapes.bounds L) u.source.expected ∧ Named.Valid L.height u :=
  ok.ordered.namedTerms (fun d hd => (ok.proven d hd).2) u mem

theorem Sound.topeTerms {inputs ds} (ok : Sound inputs cs ds rs)
    (a : TopeFamily.Application) (mem : Command.topeFamily a ∈ cs) :
    Derivable L (.hasType a.ctx (.shapeApp a.fn a.arg) a.result) :=
  (ok.ordered.topeFamilies mem).typed

theorem Sound.shapePointTerms {inputs ds} (ok : Sound inputs cs ds rs)
    (a : ShapePoints.Comparison) (mem : Command.shapePoints a ∈ cs) :
    Derivable L (.hasType a.ctx (.shapeApp a.fn a.left) a.result) ∧
    Derivable L (.hasType a.ctx (.shapeApp a.fn a.right) a.result) :=
  (ok.ordered.shapePointChecks mem).typed

theorem Sound.shapePointEquality {inputs ds} (ok : Sound inputs cs ds rs)
    (a : ShapePoints.Comparison) (mem : Command.shapePoints a ∈ cs) :
    Derivable L a.termEqJudgment :=
  (ok.ordered.shapePointChecks mem).termEq

/-- The ordered runner checks its ordinary submissions with no external
authorization. It uses the same finite valuation as named shape lookups. -/
theorem Sound.replayPointEquality {inputs ds} (ok : Sound inputs cs ds rs)
    (q : ShapePointReplay.Request) (mem : Command.replayPoints q ∈ cs) :
    Derivable (Shapes.bounds L) q.comparison.termEqJudgment := by
  obtain ⟨_, replay, _⟩ := ok.ordered.replayed q mem
  exact ShapePointReplay.run_termEq replay ok.history (by simp)

theorem Sound.replayPointTerms {inputs ds} (ok : Sound inputs cs ds rs)
    (q : ShapePointReplay.Request) (mem : Command.replayPoints q ∈ cs) :
    Derivable (Shapes.bounds L) (.hasType q.comparison.ctx
      (.shapeApp q.comparison.fn q.comparison.left) q.comparison.result) ∧
    Derivable (Shapes.bounds L) (.hasType q.comparison.ctx
      (.shapeApp q.comparison.fn q.comparison.right) q.comparison.result) :=
  (ok.replayPointEquality q mem).termEqTyped

theorem Sound.shapeTerms {inputs ds} (ok : Sound inputs cs ds rs)
    (u : Shapes.Use) (mem : Command.useShape u ∈ cs) : Derivable (Shapes.bounds L) u.goal :=
  ok.ordered.shapeTerms (fun d hd => (ok.proven d hd).2) u mem

end RzkCore.FullVerify.Ordered
