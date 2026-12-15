import RzkCore.C1.Shape
import RzkCore.C1.Syntax

/-!
# Raw simultaneous substitution in C1

C1 specification `8c97f8ab716bc372`, structural metatheory §§2 and 5
in edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`. The indices
ensure scoping and preservation of the lock word. Guard entailment
and typing of the images are separate judgments. Restricting a face
changes its guard and retains the same raw coordinate and term entries.

The ordinary and shape interchange studied in Hub #1612 is shared on
unlocked interval syntax with ordinary binders and raw restrictions.
The C1 action also traverses annotated lock, observer, and ordered patch
slots. The common-fragment regression compares both substitution orders
on an unmarked interval arrow via explicit raw erasure.
-/

namespace RzkCore.C1

/-- The raw action on an arity-indexed guard carrier. -/
class GuardAction (Guard : Nat → Type) where
  subst : ShapeTuple m k → Guard k → Guard m
  subst_id (guard : Guard k) : subst (ShapeTuple.id k) guard = guard
  subst_comp (guard : Guard k) (τ : ShapeTuple l m) (σ : ShapeTuple m k) :
    subst (τ.comp σ) guard = subst τ (subst σ guard)

attribute [simp] GuardAction.subst_id

/-- Shape components of a block map. Flat blocks have empty shape data. -/
def BlockShapeMap : ShapeSize mode → ShapeSize mode → Type
  | .flat, .flat => Unit
  | .directed k, .directed m => ShapeTuple m k

namespace BlockShapeMap

def identity : (size : ShapeSize mode) → BlockShapeMap size size
  | .flat => ()
  | .directed k => ShapeTuple.id k

def emptyTo : (shapes : ShapeSize mode) → BlockShapeMap (ShapeSize.empty mode) shapes
  | .flat => ()
  | .directed _ => Fin.elim0

def comp {a b c : ShapeSize mode} : BlockShapeMap b c → BlockShapeMap a b → BlockShapeMap a c :=
  match a, b, c with
  | .flat, .flat, .flat => fun _ _ => ()
  | .directed _, .directed _, .directed _ => ShapeTuple.comp

@[simp] theorem id_comp {a b : ShapeSize mode} (f : BlockShapeMap a b) :
    comp (identity b) f = f := by
  cases a <;> cases b
  · cases f; rfl
  · exact ShapeTuple.id_comp f

@[simp] theorem comp_id {a b : ShapeSize mode} (f : BlockShapeMap a b) :
    comp f (identity a) = f := by
  cases a <;> cases b
  · cases f; rfl
  · rfl

end BlockShapeMap

namespace ShapeTuple

/-- Drop the trailing coordinates, viewing the old ones in the extended scope. -/
def weaken (k extra : Nat) : ShapeTuple (k + extra) k :=
  fun i => .coord (i.castAdd extra)

/-- Keep the trailing fresh coordinates and weaken the earlier images. -/
def extend (extra : Nat) (σ : ShapeTuple m k) : ShapeTuple (m + extra) (k + extra) :=
  Fin.addCases (fun i => (σ i).subst (weaken m extra))
    (fun i => .coord (i.natAdd m))

/-- Insert a tuple in the trailing coordinates over the identity of the old coordinates. -/
def insert (tuple : ShapeTuple k extra) : ShapeTuple k (k + extra) :=
  Fin.addCases IntervalExpr.coord tuple

@[simp] theorem insert_castAdd (tuple : ShapeTuple k extra) (i : Fin k) :
    tuple.insert (i.castAdd extra) = .coord i := by simp [insert]

@[simp] theorem insert_natAdd (tuple : ShapeTuple k extra) (i : Fin extra) :
    tuple.insert (i.natAdd k) = tuple i := by simp [insert]

@[simp] theorem insert_weaken (tuple : ShapeTuple k extra) :
    tuple.insert.comp (weaken k extra) = ShapeTuple.id k := by
  funext i
  simp [ShapeTuple.comp, ShapeTuple.id, weaken, IntervalExpr.subst]

@[simp] theorem extend_castAdd (extra : Nat) (σ : ShapeTuple m k) (i : Fin k) :
    σ.extend extra (i.castAdd extra) = (σ i).subst (weaken m extra) := by
  simp [extend]

@[simp] theorem extend_natAdd (extra : Nat) (σ : ShapeTuple m k) (i : Fin extra) :
    σ.extend extra (i.natAdd k) = .coord (i.natAdd m) := by
  simp [extend]

@[simp] theorem extend_id (extra : Nat) (k : Nat) :
    (ShapeTuple.id k).extend extra = ShapeTuple.id (k + extra) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [ShapeTuple.id, IntervalExpr.subst, weaken]

theorem extend_weaken (extra : Nat) (σ : ShapeTuple m k) :
    (σ.extend extra).comp (weaken k extra) = (weaken m extra).comp σ := by
  funext i
  simp [ShapeTuple.comp, weaken, IntervalExpr.subst]

@[simp] theorem extend_comp (extra : Nat) (τ : ShapeTuple l m) (σ : ShapeTuple m k) :
    (τ.comp σ).extend extra = (τ.extend extra).comp (σ.extend extra) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [extend_castAdd]
    change ((σ j).subst τ).subst (weaken l extra) =
      (σ.extend extra (j.castAdd extra)).subst (τ.extend extra)
    rw [extend_castAdd, ← IntervalExpr.subst_comp _ (τ.extend extra), extend_weaken, IntervalExpr.subst_comp]
  · rw [extend_natAdd]
    change (IntervalExpr.coord (j.natAdd l)) =
      (σ.extend extra (j.natAdd k)).subst (τ.extend extra)
    simp [IntervalExpr.subst]

theorem insert_square (σ : ShapeTuple m k) (tuple : ShapeTuple k extra) :
    σ.comp tuple.insert = (σ.comp tuple).insert.comp (σ.extend extra) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change (tuple.insert (j.castAdd extra)).subst σ =
      (σ.extend extra (j.castAdd extra)).subst (σ.comp tuple).insert
    rw [insert_castAdd, extend_castAdd, ← IntervalExpr.subst_comp, insert_weaken]
    simp [IntervalExpr.subst]
  · change (tuple.insert (j.natAdd k)).subst σ =
      (σ.extend extra (j.natAdd k)).subst (σ.comp tuple).insert
    simp [IntervalExpr.subst, ShapeTuple.comp]

end ShapeTuple

/-- One environment entry per local variable, with a separate environment for the parent.
The domain and codomain are in the direction of action on syntax. -/
inductive Environment (Image : (mode : Mode) → Scope mode → Type) :
    {mode : Mode} → Scope mode → Scope mode → Type where
  | root (shapes : BlockShapeMap a b) (terms : Fin n → Image _ (.root b m)) :
      Environment Image (.root a n) (.root b m)
  | locked (parentMap : Environment Image parent parent')
      (shapes : BlockShapeMap a b) (terms : Fin n → Image _ (.locked parent' letter b m)) :
      Environment Image (.locked parent letter a n) (.locked parent' letter b m)

namespace Environment

def parent (map : Environment Image (.locked p letter a n) (.locked q letter b m)) :
    Environment Image p q :=
  match map with | .locked parentMap _ _ => parentMap

def variables {src dst : Scope mode} : Environment Image src dst → Fin src.terms → Image _ dst
  | .root _ terms | .locked _ _ terms => terms

def shapeTuple {src dst : Scope .directed} :
    Environment Image src dst → ShapeTuple dst.coords src.coords
  | .root (a := .directed _) (b := .directed _) shapes _ => shapes
  | .locked (a := .directed _) (b := .directed _) _ shapes _ => shapes

def freshChild {src dst : Scope mode} (map : Environment Image src dst)
    (letter : Lock mode child) : Environment Image (src.freshChild letter) (dst.freshChild letter) :=
  .locked map (BlockShapeMap.identity _) Fin.elim0

end Environment

/-- Active block shape indices, including the unique flat case. -/
def Scope.shapeSize : Scope mode → ShapeSize mode
  | .root shapes _ | .locked _ _ shapes _ => shapes

namespace Environment

def block {src dst : Scope mode} :
    Environment Image src dst → BlockShapeMap src.shapeSize dst.shapeSize
  | .root shapes _ | .locked _ shapes _ => shapes

theorem root_ext {a b : ShapeSize mode} {n m : Nat}
    {s t : Environment Image (.root a n) (.root b m)}
    (shape : s.block = t.block) (term : ∀ i, s.variables i = t.variables i) : s = t := by
  cases s
  cases t
  exact congr (congrArg Environment.root shape) (funext term)

theorem locked_ext {p q : Scope source} {letter : Lock source mode}
    {a b : ShapeSize mode} {n m : Nat}
    {s t : Environment Image (.locked p letter a n) (.locked q letter b m)}
    (parent : s.parent = t.parent) (shape : s.block = t.block)
    (term : ∀ i, s.variables i = t.variables i) : s = t := by
  cases s
  cases t
  exact congr (congr (congrArg Environment.locked parent) shape) (funext term)

section

variable {I J K : (mode : Mode) → Scope mode → Type}
  (applyImage : {mode : Mode} → {b c : Scope mode} → Environment J b c → I mode b → K mode c)

/-- Compose block data, applying the later environment to each earlier image. -/
def zip {a b c : Scope mode} : Environment J b c → Environment I a b → Environment K a c
  | .root τ g, .root σ f =>
      .root (τ.comp σ) (fun i => applyImage (.root τ g) (f i))
  | .locked t τ g, .locked s σ f =>
      .locked (zip t s) (τ.comp σ) (fun i => applyImage (.locked t τ g) (f i))

theorem zip_variables {a b c : Scope mode} (t : Environment J b c) (s : Environment I a b)
    (i : Fin a.terms) :
    (zip applyImage t s).variables i = applyImage t (s.variables i) := by
  cases s <;> cases t <;> rfl

theorem zip_block {a b c : Scope mode} (t : Environment J b c) (s : Environment I a b) :
    (zip applyImage t s).block = t.block.comp s.block := by
  cases s <;> cases t <;> rfl

theorem zip_shapeTuple {a b c : Scope .directed} (t : Environment J b c) (s : Environment I a b) :
    (zip applyImage t s).shapeTuple = t.shapeTuple.comp s.shapeTuple := by
  cases s <;> cases t <;> (repeat cases ‹ShapeSize .directed›) <;> rfl

theorem zip_freshChild {a b c : Scope mode} (t : Environment J b c) (s : Environment I a b)
    (letter : Lock mode child) :
    (zip applyImage t s).freshChild letter = zip applyImage (t.freshChild letter) (s.freshChild letter) :=
  locked_ext rfl (BlockShapeMap.id_comp (BlockShapeMap.identity (ShapeSize.empty child))).symm
    (fun i => i.elim0)

theorem zip_parent {p q r : Scope source} {letter : Lock source mode}
    {a b c : ShapeSize mode} {n m l : Nat}
    (t : Environment J (.locked q letter b m) (.locked r letter c l))
    (s : Environment I (.locked p letter a n) (.locked q letter b m)) :
    (zip applyImage t s).parent = zip applyImage t.parent s.parent := by
  cases s <;> cases t <;> rfl

end

end Environment

/-- A map with arbitrary coordinate images and variable-only ordinary images. -/
abbrev Rename {mode : Mode} (src dst : Scope mode) :=
  Environment (fun _ scope => Fin scope.terms) src dst

/-- Capture-free simultaneous shape and ordinary substitution. -/
abbrev Substitution (Guard : Nat → Type) {mode : Mode} (src dst : Scope mode) :=
  Environment (fun _ scope => Tm IntervalExpr Guard scope) src dst

private def bindVariables (variables : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (variables i).castSucc)

namespace Rename

def identity : (scope : Scope mode) → Rename scope scope
  | .root shapes _ => .root (BlockShapeMap.identity shapes) id
  | .locked parent _ shapes _ => .locked (identity parent) (BlockShapeMap.identity shapes) id

def comp {a b c : Scope mode} (t : Rename b c) (s : Rename a b) : Rename a c :=
  Environment.zip (fun map i => map.variables i) t s

def bind {src dst : Scope mode} : Rename src dst → Rename src.bind dst.bind
  | .root shapes terms => .root shapes (bindVariables terms)
  | .locked parentMap shapes terms => .locked parentMap shapes (bindVariables terms)

def extendShapes (extra : Nat) {src dst : Scope .directed} :
    Rename src dst → Rename (src.extendShapes extra) (dst.extendShapes extra)
  | .root (a := .directed _) (b := .directed _) shapes terms => .root (shapes.extend extra) terms
  | .locked (a := .directed _) (b := .directed _) parentMap shapes terms =>
      .locked parentMap (shapes.extend extra) terms

/-- The local prefix inclusion keeps parent blocks intact. -/
def weakenTerms (scope : Scope mode) (count : Nat) (h : scope.terms ≤ count) :
    Rename scope (scope.withTerms count) :=
  match scope with
  | .root shapes _ => .root (BlockShapeMap.identity shapes) (Fin.castLE h)
  | .locked parent _ shapes _ =>
      .locked (identity parent) (BlockShapeMap.identity shapes) (Fin.castLE h)

def weakenTerm (scope : Scope mode) : Rename scope scope.bind :=
  weakenTerms scope (scope.terms + 1) (Nat.le_succ _)

def weakenShapes (scope : Scope .directed) (extra : Nat) : Rename scope (scope.extendShapes extra) :=
  match scope with
  | .root (.directed k) _ => .root (ShapeTuple.weaken k extra) id
  | .locked parent _ (.directed k) _ => .locked (identity parent) (ShapeTuple.weaken k extra) id

end Rename

/-- Interface used to share the single traversal across renaming and substitution. -/
private structure Action (Guard : Nat → Type) (Image : (mode : Mode) → Scope mode → Type) where
  term {mode : Mode} {src dst : Scope mode} :
    Environment Image src dst → Fin src.terms → Tm IntervalExpr Guard dst
  bind {mode : Mode} {src dst : Scope mode} :
    Environment Image src dst → Environment Image src.bind dst.bind
  extend {src dst : Scope .directed} (extra : Nat) :
    Environment Image src dst → Environment Image (src.extendShapes extra) (dst.extendShapes extra)

variable {Guard : Nat → Type} [GuardAction Guard]

section
variable {Image : (mode : Mode) → Scope mode → Type} (act : Action Guard Image)

mutual

private def Ty.act : {mode : Mode} → {scope target : Scope mode} → {level : Nat} →
    Environment Image scope target → Ty IntervalExpr Guard scope level → Ty IntervalExpr Guard target level
  | _, _, _, _, _, .unit => .unit
  | _, _, _, _, _, .marked => .marked
  | _, _, _, _, map, .family term => .family (term.act map)
  | _, _, _, _, map, .pi binder => .pi (binder.act map)
  | _, _, _, _, map, .sigma binder => .sigma (binder.act map)
  | _, _, _, _, map, .identity type left right =>
      .identity (type.act map) (left.act map) (right.act map)
  | _, _, _, _, map, .modal letter type => .modal letter (type.act (map.freshChild letter))
  | _, _, _, _, _, .universe level => .universe level
  | _, _, _, _, map, .el level term => .el level (term.act map)
  | _, _, _, _, map, .lift type => .lift (type.act map)
  | _, _, _, _, map, .extension label => .extension (label.act map)

private def Binder.act {scope target : Scope mode} (map : Environment Image scope target) :
    Binder IntervalExpr Guard scope domainLevel bodyLevel →
      Binder IntervalExpr Guard target domainLevel bodyLevel
  | .mk domain body => .mk (domain.act map) (body.act (act.bind map))

private def Tm.act : {mode : Mode} → {scope target : Scope mode} →
    Environment Image scope target → Tm IntervalExpr Guard scope → Tm IntervalExpr Guard target
  | _, _, _, map, .var index => act.term map index
  | _, _, _, _, .star => .star
  | _, _, _, map, .line point => .line (point.subst map.shapeTuple)
  | _, _, _, map, .lam binder body => .lam (binder.act map) (body.act (act.bind map))
  | _, _, _, map, .app binder fn arg => .app (binder.act map) (fn.act map) (arg.act map)
  | _, _, _, map, .pair binder fst snd => .pair (binder.act map) (fst.act map) (snd.act map)
  | _, _, _, map, .fst binder pair => .fst (binder.act map) (pair.act map)
  | _, _, _, map, .snd binder pair => .snd (binder.act map) (pair.act map)
  | _, _, _, map, .refl type point => .refl (type.act map) (point.act map)
  | _, _, _, map, .j type point motive reflCase endpoint path =>
      .j (type.act map) (point.act map) (motive.act (act.bind (act.bind map)))
        (reflCase.act map) (endpoint.act map) (path.act map)
  | _, _, _, map, .box letter type body =>
      .box letter (type.act (map.freshChild letter)) (body.act (map.freshChild letter))
  | _, _, _, .locked parentMap _ _, .openBox letter type term =>
      .openBox letter (type.act (parentMap.freshChild letter)) (term.act parentMap)
  | _, _, _, map, .quote type => .quote (type.act map)
  | _, _, _, map, .up type term => .up (type.act map) (term.act map)
  | _, _, _, map, .down type term => .down (type.act map) (term.act map)
  | _, _, _, map, .abs label body => .abs (label.act map) (body.act (act.extend _ map))
  | _, _, _, map, .eval label term tuple =>
      .eval (label.act map) (term.act map)
        (fun i => (tuple i).subst map.shapeTuple)

private def Extension.act {scope target : Scope .directed} (map : Environment Image scope target) :
    Extension IntervalExpr Guard scope arity level → Extension IntervalExpr Guard target arity level
  | .mk arity guard body patches tag =>
      let domainMap := act.extend arity map
      .mk arity (GuardAction.subst domainMap.shapeTuple guard) (body.act domainMap)
        (patches.act domainMap) (tag.act domainMap)

private def Patches.act {scope target : Scope .directed} (map : Environment Image scope target) :
    Patches IntervalExpr Guard scope → Patches IntervalExpr Guard target
  | .nil => .nil
  | .cons face body tail =>
      .cons (GuardAction.subst map.shapeTuple face) (body.act map) (tail.act map)

private def Tag.act {scope target : Scope .directed} (map : Environment Image scope target) :
    Tag IntervalExpr Guard scope → Tag IntervalExpr Guard target
  | .plain => .plain
  | .fixed observer => .fixed (observer.act (act.bind map))
  | .moving observer => .moving (observer.act (act.bind map))

end

end

private def renameAction (Guard : Nat → Type) : Action Guard (fun _ scope => Fin scope.terms) where
  term map index := .var (map.variables index)
  bind := Rename.bind
  extend extra map := Rename.extendShapes extra map

/-- Rename ordinary variables and apply a raw shape map. -/
def Tm.reindex {src dst : Scope mode} (term : Tm IntervalExpr Guard src) (map : Rename src dst) :
    Tm IntervalExpr Guard dst :=
  term.act (renameAction Guard) map

namespace Substitution

def ofRename {src dst : Scope mode} : Rename src dst → Substitution Guard src dst
  | .root shapes terms => .root shapes fun i => .var (terms i)
  | .locked parentMap shapes terms => .locked (ofRename parentMap) shapes fun i => .var (terms i)

def identity (scope : Scope mode) : Substitution Guard scope scope :=
  ofRename (Rename.identity scope)

/-- An ordinary binder retains its last variable and weakens every earlier image. -/
def bind {src dst : Scope mode} : Substitution Guard src dst → Substitution Guard src.bind dst.bind
  | .root shapes terms =>
      .root shapes (Fin.lastCases (.var (Fin.last _))
        (fun i => (terms i).reindex (Rename.weakenTerm _)))
  | .locked parentMap shapes terms =>
      .locked parentMap shapes (Fin.lastCases (.var (Fin.last _))
        (fun i => (terms i).reindex (Rename.weakenTerm _)))

/-- A shape binder retains the fresh coordinates and weakens the ordinary images locally. -/
def extendShapes (extra : Nat) {src dst : Scope .directed} :
    Substitution Guard src dst → Substitution Guard (src.extendShapes extra) (dst.extendShapes extra)
  | .root (a := .directed _) (b := .directed _) shapes terms =>
      .root (shapes.extend extra) (fun i => (terms i).reindex (Rename.weakenShapes _ extra))
  | .locked (a := .directed _) (b := .directed _) parentMap shapes terms =>
      .locked parentMap (shapes.extend extra) (fun i => (terms i).reindex (Rename.weakenShapes _ extra))

/-- Forget the last term variable in a block. -/
def weakenTerm (scope : Scope mode) : Substitution Guard scope scope.bind :=
  ofRename (Rename.weakenTerm scope)

/-- Forget the new shape coordinates in a block. -/
def weakenShapes (scope : Scope .directed) (extra : Nat) :
    Substitution Guard scope (scope.extendShapes extra) :=
  ofRename (Rename.weakenShapes scope extra)

/-- The projection to an earlier ordinary prefix in the same block. -/
def prefixInclusion (scope : Scope mode) (count : Nat) (h : count ≤ scope.terms) :
    Substitution Guard (scope.withTerms count) scope :=
  match scope with
  | .root shapes _ => .root (BlockShapeMap.identity shapes) fun i => .var (Fin.castLE h i)
  | .locked parent _ shapes _ =>
      .locked (identity parent) (BlockShapeMap.identity shapes) fun i => .var (Fin.castLE h i)

/-- Insert a final ordinary term over the identity of its block and parent. -/
def single {scope : Scope mode} (term : Tm IntervalExpr Guard scope) :
    Substitution Guard scope.bind scope :=
  match scope with
  | .root shapes _ =>
      .root (BlockShapeMap.identity shapes) (Fin.lastCases term Tm.var)
  | .locked parent _ shapes _ =>
      .locked (identity parent) (BlockShapeMap.identity shapes) (Fin.lastCases term Tm.var)

/-- Insert a trailing tuple of shape expressions over identity coordinates and variables. -/
def insertShapes {scope : Scope .directed} (extra : Nat) (tuple : ShapeTuple scope.coords extra) :
    Substitution Guard (scope.extendShapes extra) scope :=
  match scope with
  | .root (.directed _) _ => .root tuple.insert (fun i => .var i)
  | .locked parent _ (.directed _) _ =>
      .locked (identity parent) tuple.insert (fun i => .var i)

end Substitution

private def substAction (Guard : Nat → Type) [GuardAction Guard] :
    Action Guard (fun _ scope => Tm IntervalExpr Guard scope) where
  term := Environment.variables
  bind := Substitution.bind
  extend extra map := Substitution.extendShapes extra map

def Ty.subst {src dst : Scope mode} (tree : Ty IntervalExpr Guard src level)
    (map : Substitution Guard src dst) : Ty IntervalExpr Guard dst level :=
  tree.act (substAction Guard) map

def Tm.subst {src dst : Scope mode} (tree : Tm IntervalExpr Guard src)
    (map : Substitution Guard src dst) : Tm IntervalExpr Guard dst :=
  tree.act (substAction Guard) map

def Binder.subst {src dst : Scope mode} (tree : Binder IntervalExpr Guard src domainLevel bodyLevel)
    (map : Substitution Guard src dst) : Binder IntervalExpr Guard dst domainLevel bodyLevel :=
  tree.act (substAction Guard) map

def Extension.subst {src dst : Scope .directed} (tree : Extension IntervalExpr Guard src arity level)
    (map : Substitution Guard src dst) : Extension IntervalExpr Guard dst arity level :=
  tree.act (substAction Guard) map

def Patches.subst {src dst : Scope .directed} (tree : Patches IntervalExpr Guard src)
    (map : Substitution Guard src dst) : Patches IntervalExpr Guard dst :=
  tree.act (substAction Guard) map

def Tag.subst {src dst : Scope .directed} (tree : Tag IntervalExpr Guard src)
    (map : Substitution Guard src dst) : Tag IntervalExpr Guard dst :=
  tree.act (substAction Guard) map

namespace Substitution

/-- Compose a renaming first, then a substitution. -/
def pre {a b c : Scope mode} (t : Substitution Guard b c) (s : Rename a b) : Substitution Guard a c :=
  Environment.zip (fun map i => map.variables i) t s

/-- Compose a substitution first, then a renaming. -/
def post {a b c : Scope mode} (t : Rename b c) (s : Substitution Guard a b) : Substitution Guard a c :=
  Environment.zip (fun map term => term.reindex map) t s

/-- Compose raw substitutions in the order of `ShapeTuple.comp`. -/
def comp {a b c : Scope mode} (t : Substitution Guard b c)
    (s : Substitution Guard a b) : Substitution Guard a c :=
  Environment.zip (fun map term => term.subst map) t s

end Substitution

/-- Opening uses the parent's entries for the operand and its fresh extension for the annotation. -/
theorem Tm.subst_openBox {p q : Scope source} (letter : Lock source mode)
    {a b : ShapeSize mode} {n m : Nat} (map : Substitution Guard p q)
    (shapes : BlockShapeMap a b)
    (terms : Fin n → Tm IntervalExpr Guard (.locked q letter b m))
    (annotation : Ty IntervalExpr Guard (p.freshChild letter) level)
    (operand : Tm IntervalExpr Guard p) :
    (Tm.openBox (shapes := a) letter annotation operand).subst (.locked map shapes terms) =
      .openBox letter (annotation.subst (map.freshChild letter)) (operand.subst map) := rfl

private theorem Tm.act_openBox {Image : (mode : Mode) → Scope mode → Type}
    (act : Action Guard Image) {p q : Scope source} (letter : Lock source mode)
    {a b : ShapeSize mode} {n m : Nat}
    (map : Environment Image (.locked p letter a n) (.locked q letter b m))
    (annotation : Ty IntervalExpr Guard (p.freshChild letter) level)
    (operand : Tm IntervalExpr Guard p) :
    (Tm.openBox (shapes := a) letter annotation operand).act act map =
      .openBox letter (annotation.act act (map.parent.freshChild letter)) (operand.act act map.parent) := by
  cases map
  rfl

/-- The equations on maps that suffice for fusion of the recursive action. -/
private structure Fusion {I J K : (mode : Mode) → Scope mode → Type}
    (first : Action Guard I) (second : Action Guard J) (combined : Action Guard K) where
  comp {mode : Mode} {a b c : Scope mode} :
    Environment J b c → Environment I a b → Environment K a c
  term {mode : Mode} {a b c : Scope mode} (t : Environment J b c) (s : Environment I a b)
      (i : Fin a.terms) :
    combined.term (comp t s) i = (first.term s i).act second t
  shape {a b c : Scope .directed} (t : Environment J b c) (s : Environment I a b) :
    (comp t s).shapeTuple = t.shapeTuple.comp s.shapeTuple
  bind {mode : Mode} {a b c : Scope mode} (t : Environment J b c) (s : Environment I a b) :
    combined.bind (comp t s) = comp (second.bind t) (first.bind s)
  extend {a b c : Scope .directed} (extra : Nat) (t : Environment J b c) (s : Environment I a b) :
    combined.extend extra (comp t s) = comp (second.extend extra t) (first.extend extra s)
  fresh {source mode : Mode} {a b c : Scope source} (letter : Lock source mode)
      (t : Environment J b c) (s : Environment I a b) :
    (comp t s).freshChild letter = comp (t.freshChild letter) (s.freshChild letter)
  parent {source mode : Mode} {p q r : Scope source} {letter : Lock source mode}
      {a b c : ShapeSize mode} {n m l : Nat}
      (t : Environment J (.locked q letter b m) (.locked r letter c l))
      (s : Environment I (.locked p letter a n) (.locked q letter b m)) :
    (comp t s).parent = comp t.parent s.parent

section
variable {I J K : (mode : Mode) → Scope mode → Type}
  {first : Action Guard I} {second : Action Guard J} {combined : Action Guard K}
  (fusion : Fusion first second combined)

mutual

private theorem Ty.act_comp :
    {mode : Mode} → {a b c : Scope mode} → {level : Nat} →
    (tree : Ty IntervalExpr Guard a level) →
    (t : Environment J b c) → (s : Environment I a b) →
    tree.act combined (fusion.comp t s) = (tree.act first s).act second t
  | _, _, _, _, _, .unit, _, _ => rfl
  | _, _, _, _, _, .marked, _, _ => rfl
  | _, _, _, _, _, .family term, _, _ => by
    simp only [Ty.act, Tm.act_comp]
  | _, _, _, _, _, .pi binder, _, _ => by
    simp only [Ty.act, Binder.act_comp]
  | _, _, _, _, _, .sigma binder, _, _ => by
    simp only [Ty.act, Binder.act_comp]
  | _, _, _, _, _, .identity type left right, _, _ => by
    simp only [Ty.act, Ty.act_comp, Tm.act_comp]
  | _, _, _, _, _, .modal letter type, _, _ => by
    simp only [Ty.act, fusion.fresh, Ty.act_comp]
  | _, _, _, _, _, .universe _, _, _ => rfl
  | _, _, _, _, _, .el _ term, _, _ => by
    simp only [Ty.act, Tm.act_comp]
  | _, _, _, _, _, .lift type, _, _ => by
    simp only [Ty.act, Ty.act_comp]
  | _, _, _, _, _, .extension label, _, _ => by
    simp only [Ty.act, Extension.act_comp]
termination_by structural _ _ _ _ _ tree _ _ => tree

private theorem Binder.act_comp :
    {mode : Mode} → {a b c : Scope mode} → {domainLevel bodyLevel : Nat} →
    (tree : Binder IntervalExpr Guard a domainLevel bodyLevel) →
    (t : Environment J b c) → (s : Environment I a b) →
    tree.act combined (fusion.comp t s) = (tree.act first s).act second t
  | _, _, _, _, _, _, .mk domain body, _, _ => by
    simp only [Binder.act, fusion.bind, Ty.act_comp]
termination_by structural _ _ _ _ _ _ tree _ _ => tree

private theorem Tm.act_comp :
    {mode : Mode} → {a b c : Scope mode} →
    (tree : Tm IntervalExpr Guard a) →
    (t : Environment J b c) → (s : Environment I a b) →
    tree.act combined (fusion.comp t s) = (tree.act first s).act second t
  | _, _, _, _, .var index, _, _ => by
    simp only [Tm.act, fusion.term]
  | _, _, _, _, .star, _, _ => rfl
  | _, _, _, _, .line point, _, _ => by
    simp only [Tm.act, fusion.shape, IntervalExpr.subst_comp]
  | _, _, _, _, .lam binder body, _, _ => by
    simp only [Tm.act, fusion.bind, Binder.act_comp, Tm.act_comp]
  | _, _, _, _, .app binder fn arg, _, _ => by
    simp only [Tm.act, Binder.act_comp, Tm.act_comp]
  | _, _, _, _, .pair binder first second, _, _ => by
    simp only [Tm.act, Binder.act_comp, Tm.act_comp]
  | _, _, _, _, .fst binder pair, _, _ => by
    simp only [Tm.act, Binder.act_comp, Tm.act_comp]
  | _, _, _, _, .snd binder pair, _, _ => by
    simp only [Tm.act, Binder.act_comp, Tm.act_comp]
  | _, _, _, _, .refl type point, _, _ => by
    simp only [Tm.act, Ty.act_comp, Tm.act_comp]
  | _, _, _, _, .j type point motive reflCase endpoint path, _, _ => by
    simp only [Tm.act, fusion.bind, Ty.act_comp, Tm.act_comp]
  | _, _, _, _, .box letter type term, _, _ => by
    simp only [Tm.act, fusion.fresh, Ty.act_comp, Tm.act_comp]
  | _, _, _, _, .openBox letter type term, .locked tp tsh tv, .locked sp ssh sv => by
    rw [Tm.act_openBox, Tm.act_openBox, fusion.parent, fusion.fresh]
    simp only [Environment.parent]
    rw [Ty.act_comp type (tp.freshChild letter) (sp.freshChild letter),
      Tm.act_comp term tp sp]
    rfl
  | _, _, _, _, .quote type, _, _ => by
    simp only [Tm.act, Ty.act_comp]
  | _, _, _, _, .up type term, _, _ => by
    simp only [Tm.act, Ty.act_comp, Tm.act_comp]
  | _, _, _, _, .down type term, _, _ => by
    simp only [Tm.act, Ty.act_comp, Tm.act_comp]
  | _, _, _, _, .abs label body, _, _ => by
    simp only [Tm.act, fusion.extend, Extension.act_comp, Tm.act_comp]
  | _, _, _, _, .eval label term tuple, _, _ => by
    simp only [Tm.act, fusion.shape, Extension.act_comp, Tm.act_comp, IntervalExpr.subst_comp]
termination_by structural _ _ _ _ tree _ _ => tree

private theorem Extension.act_comp :
    {a b c : Scope .directed} → {arity level : Nat} →
    (tree : Extension IntervalExpr Guard a arity level) →
    (t : Environment J b c) → (s : Environment I a b) →
    tree.act combined (fusion.comp t s) = (tree.act first s).act second t
  | _, _, _, _, _, .mk k guard body patches tag, _, _ => by
    simp only [Extension.act, fusion.extend, fusion.shape, GuardAction.subst_comp, Ty.act_comp,
      Patches.act_comp, Tag.act_comp]
termination_by structural _ _ _ _ _ tree _ _ => tree

private theorem Patches.act_comp :
    {a b c : Scope .directed} →
    (tree : Patches IntervalExpr Guard a) →
    (t : Environment J b c) → (s : Environment I a b) →
    tree.act combined (fusion.comp t s) = (tree.act first s).act second t
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons face body tail, _, _ => by
    simp only [Patches.act, fusion.shape, GuardAction.subst_comp, Tm.act_comp, Patches.act_comp]
termination_by structural _ _ _ tree _ _ => tree

private theorem Tag.act_comp :
    {a b c : Scope .directed} →
    (tree : Tag IntervalExpr Guard a) →
    (t : Environment J b c) → (s : Environment I a b) →
    tree.act combined (fusion.comp t s) = (tree.act first s).act second t
  | _, _, _, .plain, _, _ => rfl
  | _, _, _, .fixed observer, _, _ => by
    simp only [Tag.act, fusion.bind, Tm.act_comp]
  | _, _, _, .moving observer, _, _ => by
    simp only [Tag.act, fusion.bind, Tm.act_comp]
termination_by structural _ _ _ tree _ _ => tree

end

end

namespace Rename

@[simp] theorem identity_comp {a b : Scope mode} (s : Rename a b) :
    (identity b).comp s = s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.id_comp σ) (fun _ => rfl)
  | locked parentMap σ f ih =>
    exact Environment.locked_ext ih (BlockShapeMap.id_comp σ) (fun _ => rfl)

@[simp] theorem comp_identity {a b : Scope mode} (s : Rename a b) :
    s.comp (identity a) = s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.comp_id σ) (fun _ => rfl)
  | locked parentMap σ f ih =>
    exact Environment.locked_ext ih (BlockShapeMap.comp_id σ) (fun _ => rfl)

private theorem bindVariables_id (n : Nat) : bindVariables (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [bindVariables]

private theorem bindVariables_comp (g : Fin m → Fin l) (f : Fin n → Fin m) :
    bindVariables (g ∘ f) = bindVariables g ∘ bindVariables f := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [bindVariables]

@[simp] theorem bind_identity (a : Scope mode) : (identity a).bind = identity a.bind := by
  cases a with
  | root shapes n => exact Environment.root_ext rfl (congrFun (bindVariables_id n))
  | locked p letter shapes n =>
    exact Environment.locked_ext rfl rfl (congrFun (bindVariables_id n))

@[simp] theorem bind_comp {a b c : Scope mode} (t : Rename b c) (s : Rename a b) :
    (t.comp s).bind = t.bind.comp s.bind := by
  cases s with
  | root σ f =>
    cases t with
    | root τ g => exact Environment.root_ext rfl (congrFun (bindVariables_comp g f))
  | locked sp σ f =>
    cases t with
    | locked tp τ g => exact Environment.locked_ext rfl rfl (congrFun (bindVariables_comp g f))

@[simp] theorem extendShapes_identity (extra : Nat) (a : Scope .directed) :
    (identity a).extendShapes extra = identity (a.extendShapes extra) := by
  cases a with
  | root shapes _ | locked _ _ shapes _ =>
    cases shapes <;> simp [extendShapes, identity, Scope.extendShapes, BlockShapeMap.identity]

@[simp] theorem extendShapes_comp (extra : Nat) {a b c : Scope .directed}
    (t : Rename b c) (s : Rename a b) :
    (t.comp s).extendShapes extra = (t.extendShapes extra).comp (s.extendShapes extra) := by
  cases s with
  | root σ f =>
    cases t with
    | root τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.root_ext (ShapeTuple.extend_comp extra τ σ) (fun _ => rfl)
  | locked sp σ f =>
    cases t with
    | locked tp τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.locked_ext rfl (ShapeTuple.extend_comp extra τ σ) (fun _ => rfl)

@[simp] theorem freshChild_identity {a : Scope mode} (letter : Lock mode child) :
    (identity a).freshChild letter = identity (a.freshChild letter) :=
  Environment.locked_ext rfl rfl (fun i => i.elim0)

@[simp] theorem freshChild_comp {a b c : Scope mode} (t : Rename b c) (s : Rename a b)
    (letter : Lock mode child) :
    (t.comp s).freshChild letter = comp (t.freshChild letter) (s.freshChild letter) :=
  Environment.zip_freshChild _ t s letter

theorem parent_comp {p q r : Scope source} {letter : Lock source mode}
    {a b c : ShapeSize mode} {n m l : Nat}
    (t : Rename (.locked q letter b m) (.locked r letter c l))
    (s : Rename (.locked p letter a n) (.locked q letter b m)) :
    (t.comp s).parent = comp t.parent s.parent := by cases s <;> cases t <;> rfl

theorem shapeTuple_comp {a b c : Scope .directed} (t : Rename b c) (s : Rename a b) :
    (t.comp s).shapeTuple = t.shapeTuple.comp s.shapeTuple := by
  cases s <;> cases t <;> (repeat cases ‹ShapeSize .directed›) <;> rfl

end Rename

private def renameFusion (Guard : Nat → Type) [GuardAction Guard] :
    Fusion (renameAction Guard) (renameAction Guard) (renameAction Guard) where
  comp := Rename.comp
  term t s i := by cases s <;> cases t <;> rfl
  shape := Rename.shapeTuple_comp
  bind := Rename.bind_comp
  extend extra t s := Rename.extendShapes_comp extra t s
  fresh letter t s := Rename.freshChild_comp t s letter
  parent := Rename.parent_comp

theorem Tm.reindex_comp {a b c : Scope mode} (tree : Tm IntervalExpr Guard a)
    (t : Rename b c) (s : Rename a b) :
    tree.reindex (t.comp s) = (tree.reindex s).reindex t :=
  tree.act_comp (renameFusion Guard) t s

namespace Scope

@[simp] theorem terms_bind (a : Scope mode) : a.bind.terms = a.terms + 1 :=
  a.terms_withTerms _

@[simp] theorem terms_extendShapes (a : Scope .directed) (extra : Nat) :
    (a.extendShapes extra).terms = a.terms := by cases a <;> cases ‹ShapeSize .directed› <;> rfl

def earlier (a : Scope mode) (i : Fin a.terms) : Fin a.bind.terms :=
  i.castSucc.cast a.terms_bind.symm

def bound (a : Scope mode) : Fin a.bind.terms :=
  (Fin.last a.terms).cast a.terms_bind.symm

theorem bindCases (a : Scope mode) {motive : Fin a.bind.terms → Prop}
    (last : motive a.bound) (earlier : ∀ i, motive (a.earlier i)) (i : Fin a.bind.terms) :
    motive i := by
  cases a with
  | root shapes n =>
    exact Fin.lastCases (n := n) (motive := motive) last earlier i
  | locked p letter shapes n =>
    exact Fin.lastCases (n := n) (motive := motive) last earlier i

def shapeEarlier (a : Scope .directed) (extra : Nat) (i : Fin a.terms) :
    Fin (a.extendShapes extra).terms :=
  i.cast (a.terms_extendShapes extra).symm

end Scope

@[simp] theorem Tm.reindex_var {a b : Scope mode} (s : Rename a b) (i : Fin a.terms) :
    (Tm.var i).reindex s = (Tm.var (s.variables i) : Tm IntervalExpr Guard b) := rfl

@[simp] theorem Tm.subst_var {a b : Scope mode} (s : Substitution Guard a b) (i : Fin a.terms) :
    (Tm.var i).subst s = s.variables i := rfl

namespace Rename

@[simp] theorem variables_bind_bound {a b : Scope mode} (s : Rename a b) :
    s.bind.variables a.bound = b.bound := by
  cases s <;> dsimp only [bind, bindVariables, Environment.variables, Scope.bound, Scope.terms, Fin.cast]
    <;> exact Fin.lastCases_last

@[simp] theorem variables_bind_earlier {a b : Scope mode} (s : Rename a b) (i : Fin a.terms) :
    s.bind.variables (a.earlier i) = b.earlier (s.variables i) := by
  cases s <;> dsimp only [bind, bindVariables, Environment.variables, Scope.earlier, Scope.terms, Fin.cast]
    <;> exact Fin.lastCases_castSucc i

@[simp] theorem variables_extendShapes {a b : Scope .directed} (s : Rename a b)
    (extra : Nat) (i : Fin a.terms) :
    (s.extendShapes extra).variables (a.shapeEarlier extra i) =
      b.shapeEarlier extra (s.variables i) := by
  cases s <;> (repeat cases ‹ShapeSize .directed›) <;> rfl

@[simp] theorem variables_weakenTerm (a : Scope mode) (i : Fin a.terms) :
    (weakenTerm a).variables i = a.earlier i := by cases a <;> rfl

@[simp] theorem variables_weakenShapes (a : Scope .directed) (extra : Nat) (i : Fin a.terms) :
    (weakenShapes a extra).variables i = a.shapeEarlier extra i := by
  cases a <;> cases ‹ShapeSize .directed› <;> rfl

end Rename

namespace Substitution

@[simp] theorem variables_bind_bound {a b : Scope mode} (s : Substitution Guard a b) :
    s.bind.variables a.bound = .var b.bound := by
  cases s <;> dsimp only [bind, Environment.variables, Scope.bound, Scope.terms, Fin.cast]
    <;> exact Fin.lastCases_last

@[simp] theorem variables_bind_earlier {a b : Scope mode} (s : Substitution Guard a b) (i : Fin a.terms) :
    s.bind.variables (a.earlier i) = (s.variables i).reindex (Rename.weakenTerm b) := by
  cases s <;> dsimp only [bind, Environment.variables, Scope.earlier, Scope.terms, Fin.cast]
    <;> exact Fin.lastCases_castSucc i

@[simp] theorem variables_extendShapes {a b : Scope .directed} (s : Substitution Guard a b)
    (extra : Nat) (i : Fin a.terms) :
    (s.extendShapes extra).variables (a.shapeEarlier extra i) =
      (s.variables i).reindex (Rename.weakenShapes b extra) := by
  cases s <;> (repeat cases ‹ShapeSize .directed›) <;> rfl

end Substitution

namespace Rename

private theorem weakenTerm_square {a b : Scope mode} (s : Rename a b) :
    s.bind.comp (weakenTerm a) = (weakenTerm b).comp s := by
  have term i : (s.bind.comp (weakenTerm a)).variables i = ((weakenTerm b).comp s).variables i := by
    simp only [comp, Environment.zip_variables, variables_weakenTerm, variables_bind_earlier]
  cases s with
  | root σ f =>
    exact Environment.root_ext ((BlockShapeMap.comp_id σ).trans (BlockShapeMap.id_comp σ).symm) term
  | locked p σ f =>
    exact Environment.locked_ext ((comp_identity p).trans (identity_comp p).symm)
      ((BlockShapeMap.comp_id σ).trans (BlockShapeMap.id_comp σ).symm) term

private theorem weakenShapes_square {a b : Scope .directed} (extra : Nat) (s : Rename a b) :
    (s.extendShapes extra).comp (weakenShapes a extra) = (weakenShapes b extra).comp s := by
  cases s with
  | root σ f =>
    repeat cases ‹ShapeSize .directed›
    exact Environment.root_ext (ShapeTuple.extend_weaken extra σ) (fun _ => rfl)
  | locked p σ f =>
    repeat cases ‹ShapeSize .directed›
    exact Environment.locked_ext ((comp_identity p).trans (identity_comp p).symm)
      (ShapeTuple.extend_weaken extra σ) (fun _ => rfl)

end Rename

namespace Substitution

private theorem pre_bind {a b c : Scope mode} (t : Substitution Guard b c) (s : Rename a b) :
    (t.pre s).bind = t.bind.pre s.bind := by
  have term i : (t.pre s).bind.variables i = (t.bind.pre s.bind).variables i := by
    refine a.bindCases (motive := fun i => (t.pre s).bind.variables i = (t.bind.pre s.bind).variables i)
      ?_ (fun j => ?_) i
    · simp only [variables_bind_bound, pre, Environment.zip_variables, Rename.variables_bind_bound]
    · simp only [variables_bind_earlier, pre, Environment.zip_variables, Rename.variables_bind_earlier]
  cases s <;> cases t
  · exact Environment.root_ext rfl term
  · exact Environment.locked_ext rfl rfl term

private theorem pre_extend {a b c : Scope .directed} (extra : Nat)
    (t : Substitution Guard b c) (s : Rename a b) :
    (t.pre s).extendShapes extra = (t.extendShapes extra).pre (s.extendShapes extra) := by
  cases s with
  | root σ f =>
    cases t with
    | root τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.root_ext (ShapeTuple.extend_comp extra τ σ) (fun _ => rfl)
  | locked sp σ f =>
    cases t with
    | locked tp τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.locked_ext rfl (ShapeTuple.extend_comp extra τ σ) (fun _ => rfl)

end Substitution

private def preFusion (Guard : Nat → Type) [GuardAction Guard] :
    Fusion (renameAction Guard) (substAction Guard) (substAction Guard) where
  comp := Substitution.pre
  term t s i := by cases s <;> cases t <;> rfl
  shape t s := Environment.zip_shapeTuple _ t s
  bind := Substitution.pre_bind
  extend extra t s := Substitution.pre_extend extra t s
  fresh letter t s := Environment.zip_freshChild _ t s letter
  parent t s := Environment.zip_parent _ t s

private theorem Tm.subst_reindex {a b c : Scope mode} (tree : Tm IntervalExpr Guard a)
    (t : Substitution Guard b c) (s : Rename a b) :
    (tree.reindex s).subst t = tree.subst (t.pre s) :=
  (tree.act_comp (preFusion Guard) t s).symm

namespace Substitution

private theorem post_bind {a b c : Scope mode} (t : Rename b c) (s : Substitution Guard a b) :
    (post t s).bind = post t.bind s.bind := by
  have term i : (post t s).bind.variables i = (post t.bind s.bind).variables i := by
    refine a.bindCases (motive := fun i => (post t s).bind.variables i = (post t.bind s.bind).variables i)
      ?_ (fun j => ?_) i
    · simp only [variables_bind_bound, post, Environment.zip_variables, Tm.reindex_var,
        Rename.variables_bind_bound]
    · simp only [variables_bind_earlier, post, Environment.zip_variables]
      rw [← Tm.reindex_comp, ← Tm.reindex_comp, Rename.weakenTerm_square]
  cases s <;> cases t
  · exact Environment.root_ext rfl term
  · exact Environment.locked_ext rfl rfl term

private theorem post_extend {a b c : Scope .directed} (extra : Nat)
    (t : Rename b c) (s : Substitution Guard a b) :
    (post t s).extendShapes extra = post (t.extendShapes extra) (s.extendShapes extra) := by
  have term i : ((post t s).extendShapes extra).variables i =
      (post (t.extendShapes extra) (s.extendShapes extra)).variables i := by
    let j : Fin a.terms := i.cast (a.terms_extendShapes extra)
    have h : a.shapeEarlier extra j = i := by simp [Scope.shapeEarlier, j]
    rw [← h]
    simp only [variables_extendShapes, post, Environment.zip_variables]
    rw [← Tm.reindex_comp, ← Tm.reindex_comp, Rename.weakenShapes_square]
  cases s with
  | root σ f =>
    cases t with
    | root τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.root_ext (ShapeTuple.extend_comp extra τ σ) term
  | locked sp σ f =>
    cases t with
    | locked tp τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.locked_ext rfl (ShapeTuple.extend_comp extra τ σ) term

end Substitution

private def postFusion (Guard : Nat → Type) [GuardAction Guard] :
    Fusion (substAction Guard) (renameAction Guard) (substAction Guard) where
  comp := Substitution.post
  term t s i := Environment.zip_variables _ t s i
  shape t s := Environment.zip_shapeTuple _ t s
  bind := Substitution.post_bind
  extend extra t s := Substitution.post_extend extra t s
  fresh letter t s := Environment.zip_freshChild _ t s letter
  parent t s := Environment.zip_parent _ t s

private theorem Tm.reindex_subst {a b c : Scope mode} (tree : Tm IntervalExpr Guard a)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t = tree.subst (Substitution.post t s) :=
  (tree.act_comp (postFusion Guard) t s).symm

/-- Identity maps for the shared traversal. -/
private structure Neutral {Image : (mode : Mode) → Scope mode → Type} (act : Action Guard Image) where
  map {mode : Mode} (a : Scope mode) : Environment Image a a
  term {mode : Mode} (a : Scope mode) (i : Fin a.terms) : act.term (map a) i = .var i
  shape (a : Scope .directed) : (map a).shapeTuple = ShapeTuple.id a.coords
  bind {mode : Mode} (a : Scope mode) : act.bind (map a) = map a.bind
  extend (extra : Nat) (a : Scope .directed) : act.extend extra (map a) = map (a.extendShapes extra)
  fresh {mode child : Mode} (a : Scope mode) (letter : Lock mode child) :
    (map a).freshChild letter = map (a.freshChild letter)
  parent {source mode : Mode} (p : Scope source) (letter : Lock source mode)
      (a : ShapeSize mode) (n : Nat) : (map (.locked p letter a n)).parent = map p

section
variable {Image : (mode : Mode) → Scope mode → Type} {act : Action Guard Image}
  (neutral : Neutral act)

mutual

private theorem Ty.act_id :
    {mode : Mode} → {a : Scope mode} → {level : Nat} →
    (tree : Ty IntervalExpr Guard a level) →
    tree.act act (neutral.map a) = tree
  | _, _, _, .unit => rfl
  | _, _, _, .marked => rfl
  | _, _, _, .family term => by
    simp only [Ty.act, Tm.act_id]
  | _, _, _, .pi binder => by
    simp only [Ty.act, Binder.act_id]
  | _, _, _, .sigma binder => by
    simp only [Ty.act, Binder.act_id]
  | _, _, _, .identity type left right => by
    simp only [Ty.act, Ty.act_id, Tm.act_id]
  | _, _, _, .modal letter type => by
    simp only [Ty.act, neutral.fresh, Ty.act_id]
  | _, _, _, .universe _ => rfl
  | _, _, _, .el _ term => by
    simp only [Ty.act, Tm.act_id]
  | _, _, _, .lift type => by
    simp only [Ty.act, Ty.act_id]
  | _, _, _, .extension label => by
    simp only [Ty.act, Extension.act_id]
termination_by structural _ _ _ tree => tree

private theorem Binder.act_id :
    {mode : Mode} → {a : Scope mode} → {domainLevel bodyLevel : Nat} →
    (tree : Binder IntervalExpr Guard a domainLevel bodyLevel) →
    tree.act act (neutral.map a) = tree
  | _, _, _, _, .mk domain body => by
    simp only [Binder.act, neutral.bind, Ty.act_id]
termination_by structural _ _ _ _ tree => tree

private theorem Tm.act_id :
    {mode : Mode} → {a : Scope mode} →
    (tree : Tm IntervalExpr Guard a) →
    tree.act act (neutral.map a) = tree
  | _, _, .var index => by
    simp only [Tm.act, neutral.term]
  | _, _, .star => rfl
  | _, _, .line point => by
    simp only [Tm.act, neutral.shape, IntervalExpr.subst_id]
  | _, _, .lam binder body => by
    simp only [Tm.act, neutral.bind, Binder.act_id, Tm.act_id]
  | _, _, .app binder fn arg => by
    simp only [Tm.act, Binder.act_id, Tm.act_id]
  | _, _, .pair binder first second => by
    simp only [Tm.act, Binder.act_id, Tm.act_id]
  | _, _, .fst binder pair => by
    simp only [Tm.act, Binder.act_id, Tm.act_id]
  | _, _, .snd binder pair => by
    simp only [Tm.act, Binder.act_id, Tm.act_id]
  | _, _, .refl type point => by
    simp only [Tm.act, Ty.act_id, Tm.act_id]
  | _, _, .j type point motive reflCase endpoint path => by
    simp only [Tm.act, neutral.bind, Ty.act_id, Tm.act_id]
  | _, _, .box letter type term => by
    simp only [Tm.act, neutral.fresh, Ty.act_id, Tm.act_id]
  | _, _, .openBox letter type term => by
    rw [Tm.act_openBox, neutral.parent, neutral.fresh, Ty.act_id type, Tm.act_id term]
  | _, _, .quote type => by
    simp only [Tm.act, Ty.act_id]
  | _, _, .up type term => by
    simp only [Tm.act, Ty.act_id, Tm.act_id]
  | _, _, .down type term => by
    simp only [Tm.act, Ty.act_id, Tm.act_id]
  | _, _, .abs label body => by
    simp only [Tm.act, neutral.extend, Extension.act_id, Tm.act_id]
  | _, _, .eval label term tuple => by
    simp only [Tm.act, neutral.shape, Extension.act_id, Tm.act_id, IntervalExpr.subst_id]
termination_by structural _ _ tree => tree

private theorem Extension.act_id :
    {a : Scope .directed} → {arity level : Nat} →
    (tree : Extension IntervalExpr Guard a arity level) →
    tree.act act (neutral.map a) = tree
  | _, _, _, .mk k guard body patches tag => by
    simp only [Extension.act, neutral.extend, neutral.shape, GuardAction.subst_id, Ty.act_id,
      Patches.act_id, Tag.act_id]
termination_by structural _ _ _ tree => tree

private theorem Patches.act_id :
    {a : Scope .directed} →
    (tree : Patches IntervalExpr Guard a) →
    tree.act act (neutral.map a) = tree
  | _, .nil => rfl
  | _, .cons face body tail => by
    simp only [Patches.act, neutral.shape, GuardAction.subst_id, Tm.act_id, Patches.act_id]
termination_by structural _ tree => tree

private theorem Tag.act_id :
    {a : Scope .directed} →
    (tree : Tag IntervalExpr Guard a) →
    tree.act act (neutral.map a) = tree
  | _, .plain => rfl
  | _, .fixed observer => by
    simp only [Tag.act, neutral.bind, Tm.act_id]
  | _, .moving observer => by
    simp only [Tag.act, neutral.bind, Tm.act_id]
termination_by structural _ tree => tree

end

end

namespace Rename

@[simp] theorem variables_identity (a : Scope mode) (i : Fin a.terms) :
    (identity a).variables i = i := by cases a <;> rfl

@[simp] theorem shapeTuple_identity (a : Scope .directed) :
    (identity a).shapeTuple = ShapeTuple.id a.coords := by
  cases a <;> cases ‹ShapeSize .directed› <;> rfl

end Rename

private def renameNeutral (Guard : Nat → Type) [GuardAction Guard] :
    Neutral (renameAction Guard) where
  map := Rename.identity
  term a i := congrArg Tm.var (Rename.variables_identity a i)
  shape := Rename.shapeTuple_identity
  bind := Rename.bind_identity
  extend := Rename.extendShapes_identity
  fresh _ letter := Rename.freshChild_identity letter
  parent _ _ _ _ := rfl

@[simp] theorem Tm.reindex_id {a : Scope mode} (tree : Tm IntervalExpr Guard a) :
    tree.reindex (Rename.identity a) = tree :=
  tree.act_id (renameNeutral Guard)

namespace Substitution

omit [GuardAction Guard] in
@[simp] theorem variables_identity (a : Scope mode) (i : Fin a.terms) :
    (identity a : Substitution Guard a a).variables i = .var i := by cases a <;> rfl

omit [GuardAction Guard] in
@[simp] theorem shapeTuple_identity (a : Scope .directed) :
    (identity a : Substitution Guard a a).shapeTuple = ShapeTuple.id a.coords := by
  cases a <;> cases ‹ShapeSize .directed› <;> rfl

omit [GuardAction Guard] in
@[simp] theorem block_identity (a : Scope mode) :
    (identity a : Substitution Guard a a).block = BlockShapeMap.identity a.shapeSize := by
  cases a <;> rfl

@[simp] theorem bind_identity (a : Scope mode) :
    (identity a : Substitution Guard a a).bind = identity a.bind := by
  have term i : ((identity a : Substitution Guard a a).bind).variables i =
      (identity a.bind).variables i := by
    refine a.bindCases (motive := fun i =>
      ((identity a : Substitution Guard a a).bind).variables i = (identity a.bind).variables i)
      ?_ (fun j => ?_) i
    · simp
    · simp
  cases a
  · exact Environment.root_ext rfl term
  · exact Environment.locked_ext rfl rfl term

@[simp] theorem extendShapes_identity (extra : Nat) (a : Scope .directed) :
    (identity a : Substitution Guard a a).extendShapes extra = identity (a.extendShapes extra) := by
  have term i : ((identity a : Substitution Guard a a).extendShapes extra).variables i =
      (identity (a.extendShapes extra)).variables i := by
    let j : Fin a.terms := i.cast (a.terms_extendShapes extra)
    have h : a.shapeEarlier extra j = i := by simp [Scope.shapeEarlier, j]
    rw [← h]
    simp
  cases a with
  | root shapes _ =>
    cases shapes
    exact Environment.root_ext (ShapeTuple.extend_id _ _) term
  | locked _ _ shapes _ =>
    cases shapes
    exact Environment.locked_ext rfl (ShapeTuple.extend_id _ _) term

omit [GuardAction Guard] in
@[simp] theorem freshChild_identity {a : Scope mode} (letter : Lock mode child) :
    (identity a : Substitution Guard a a).freshChild letter = identity (a.freshChild letter) :=
  Environment.locked_ext rfl rfl (fun i => i.elim0)

end Substitution

private def substNeutral (Guard : Nat → Type) [GuardAction Guard] :
    Neutral (substAction Guard) where
  map := Substitution.identity
  term := Substitution.variables_identity
  shape := Substitution.shapeTuple_identity
  bind := Substitution.bind_identity
  extend := Substitution.extendShapes_identity
  fresh _ letter := Substitution.freshChild_identity letter
  parent _ _ _ _ := rfl

@[simp] theorem Ty.subst_id {a : Scope mode} (tree : Ty IntervalExpr Guard a level) :
    tree.subst (Substitution.identity a) = tree :=
  tree.act_id (substNeutral Guard)

@[simp] theorem Tm.subst_id {a : Scope mode} (tree : Tm IntervalExpr Guard a) :
    tree.subst (Substitution.identity a) = tree :=
  tree.act_id (substNeutral Guard)

@[simp] theorem Binder.subst_id {a : Scope mode} (tree : Binder IntervalExpr Guard a domainLevel bodyLevel) :
    tree.subst (Substitution.identity a) = tree :=
  tree.act_id (substNeutral Guard)

@[simp] theorem Extension.subst_id {a : Scope .directed} (tree : Extension IntervalExpr Guard a arity level) :
    tree.subst (Substitution.identity a) = tree :=
  tree.act_id (substNeutral Guard)

@[simp] theorem Patches.subst_id {a : Scope .directed} (tree : Patches IntervalExpr Guard a) :
    tree.subst (Substitution.identity a) = tree :=
  tree.act_id (substNeutral Guard)

@[simp] theorem Tag.subst_id {a : Scope .directed} (tree : Tag IntervalExpr Guard a) :
    tree.subst (Substitution.identity a) = tree :=
  tree.act_id (substNeutral Guard)

namespace Substitution

omit [GuardAction Guard] in
@[simp] theorem pre_identity {a b : Scope mode} (s : Substitution Guard a b) :
    s.pre (Rename.identity a) = s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.comp_id σ) (fun _ => rfl)
  | locked p σ f ih => exact Environment.locked_ext ih (BlockShapeMap.comp_id σ) (fun _ => rfl)

@[simp] theorem post_identity {a b : Scope mode} (s : Substitution Guard a b) :
    post (Rename.identity b) s = s := by
  induction s with
  | root σ f =>
    exact Environment.root_ext (BlockShapeMap.id_comp σ) (fun i => (f i).reindex_id)
  | locked p σ f ih =>
    exact Environment.locked_ext ih (BlockShapeMap.id_comp σ) (fun i => (f i).reindex_id)

private theorem pre_weakenTerm {a b : Scope mode} (s : Substitution Guard a b) :
    s.bind.pre (Rename.weakenTerm a) = post (Rename.weakenTerm b) s := by
  have term i : (s.bind.pre (Rename.weakenTerm a)).variables i =
      (post (Rename.weakenTerm b) s).variables i := by
    simp only [pre, post, Environment.zip_variables, Rename.variables_weakenTerm, variables_bind_earlier]
  cases s with
  | root σ f =>
    exact Environment.root_ext ((BlockShapeMap.comp_id σ).trans (BlockShapeMap.id_comp σ).symm) term
  | locked p σ f =>
    exact Environment.locked_ext ((pre_identity p).trans (post_identity p).symm)
      ((BlockShapeMap.comp_id σ).trans (BlockShapeMap.id_comp σ).symm) term

private theorem pre_weakenShapes {a b : Scope .directed} (extra : Nat) (s : Substitution Guard a b) :
    (s.extendShapes extra).pre (Rename.weakenShapes a extra) = post (Rename.weakenShapes b extra) s := by
  have term i : ((s.extendShapes extra).pre (Rename.weakenShapes a extra)).variables i =
      (post (Rename.weakenShapes b extra) s).variables i := by
    simp only [pre, post, Environment.zip_variables, Rename.variables_weakenShapes, variables_extendShapes]
  cases s with
  | root σ f =>
    repeat cases ‹ShapeSize .directed›
    exact Environment.root_ext (ShapeTuple.extend_weaken extra σ) term
  | locked p σ f =>
    repeat cases ‹ShapeSize .directed›
    exact Environment.locked_ext ((pre_identity p).trans (post_identity p).symm)
      (ShapeTuple.extend_weaken extra σ) term

/-- Composition commutes with retaining an ordinary bound variable. -/
@[simp] theorem bind_comp {a b c : Scope mode} (t : Substitution Guard b c)
    (s : Substitution Guard a b) :
    (t.comp s).bind = t.bind.comp s.bind := by
  have term i : (t.comp s).bind.variables i = (t.bind.comp s.bind).variables i := by
    refine a.bindCases (motive := fun i => (t.comp s).bind.variables i = (t.bind.comp s.bind).variables i)
      ?_ (fun j => ?_) i
    · simp only [variables_bind_bound, comp, Environment.zip_variables, Tm.subst_var]
    · simp only [variables_bind_earlier, comp, Environment.zip_variables]
      rw [Tm.reindex_subst, Tm.subst_reindex, pre_weakenTerm]
  cases s <;> cases t
  · exact Environment.root_ext rfl term
  · exact Environment.locked_ext rfl rfl term

/-- Composition commutes with retaining trailing fresh coordinates. -/
@[simp] theorem extendShapes_comp (extra : Nat) {a b c : Scope .directed}
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    (t.comp s).extendShapes extra = (t.extendShapes extra).comp (s.extendShapes extra) := by
  have term i : ((t.comp s).extendShapes extra).variables i =
      ((t.extendShapes extra).comp (s.extendShapes extra)).variables i := by
    let j : Fin a.terms := i.cast (a.terms_extendShapes extra)
    have h : a.shapeEarlier extra j = i := by simp [Scope.shapeEarlier, j]
    rw [← h]
    simp only [variables_extendShapes, comp, Environment.zip_variables]
    rw [Tm.reindex_subst, Tm.subst_reindex, pre_weakenShapes]
  cases s with
  | root σ f =>
    cases t with
    | root τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.root_ext (ShapeTuple.extend_comp extra τ σ) term
  | locked sp σ f =>
    cases t with
    | locked tp τ g =>
      repeat cases ‹ShapeSize .directed›
      exact Environment.locked_ext rfl (ShapeTuple.extend_comp extra τ σ) term

theorem variables_comp {a b c : Scope mode} (t : Substitution Guard b c)
    (s : Substitution Guard a b) (i : Fin a.terms) :
    (t.comp s).variables i = (s.variables i).subst t :=
  Environment.zip_variables _ t s i

theorem shapeTuple_comp {a b c : Scope .directed} (t : Substitution Guard b c)
    (s : Substitution Guard a b) : (t.comp s).shapeTuple = t.shapeTuple.comp s.shapeTuple :=
  Environment.zip_shapeTuple _ t s

@[simp] theorem freshChild_comp {a b c : Scope mode} (t : Substitution Guard b c)
    (s : Substitution Guard a b) (letter : Lock mode child) :
    (t.comp s).freshChild letter = comp (t.freshChild letter) (s.freshChild letter) :=
  Environment.zip_freshChild _ t s letter

theorem parent_comp {p q r : Scope source} {letter : Lock source mode}
    {a b c : ShapeSize mode} {n m l : Nat}
    (t : Substitution Guard (.locked q letter b m) (.locked r letter c l))
    (s : Substitution Guard (.locked p letter a n) (.locked q letter b m)) :
    (t.comp s).parent = comp t.parent s.parent :=
  Environment.zip_parent _ t s

end Substitution

private def substFusion (Guard : Nat → Type) [GuardAction Guard] :
    Fusion (substAction Guard) (substAction Guard) (substAction Guard) where
  comp := Substitution.comp
  term := Substitution.variables_comp
  shape := Substitution.shapeTuple_comp
  bind := Substitution.bind_comp
  extend extra t s := Substitution.extendShapes_comp extra t s
  fresh letter t s := Substitution.freshChild_comp t s letter
  parent := Substitution.parent_comp

theorem Ty.subst_comp {a b c : Scope mode} (tree : Ty IntervalExpr Guard a level)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    tree.subst (t.comp s) = (tree.subst s).subst t :=
  tree.act_comp (substFusion Guard) t s

theorem Tm.subst_comp {a b c : Scope mode} (tree : Tm IntervalExpr Guard a)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    tree.subst (t.comp s) = (tree.subst s).subst t :=
  tree.act_comp (substFusion Guard) t s

theorem Binder.subst_comp {a b c : Scope mode} (tree : Binder IntervalExpr Guard a domainLevel bodyLevel)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    tree.subst (t.comp s) = (tree.subst s).subst t :=
  tree.act_comp (substFusion Guard) t s

theorem Extension.subst_comp {a b c : Scope .directed} (tree : Extension IntervalExpr Guard a arity level)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    tree.subst (t.comp s) = (tree.subst s).subst t :=
  tree.act_comp (substFusion Guard) t s

theorem Patches.subst_comp {a b c : Scope .directed} (tree : Patches IntervalExpr Guard a)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    tree.subst (t.comp s) = (tree.subst s).subst t :=
  tree.act_comp (substFusion Guard) t s

theorem Tag.subst_comp {a b c : Scope .directed} (tree : Tag IntervalExpr Guard a)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    tree.subst (t.comp s) = (tree.subst s).subst t :=
  tree.act_comp (substFusion Guard) t s

namespace BlockShapeMap

theorem comp_assoc {a b c d : ShapeSize mode}
    (u : BlockShapeMap c d) (t : BlockShapeMap b c) (s : BlockShapeMap a b) :
    comp (comp u t) s = comp u (comp t s) := by
  cases a <;> cases b <;> cases c <;> cases d
  · rfl
  · exact ShapeTuple.comp_assoc u t s

end BlockShapeMap

namespace Substitution

@[simp] theorem identity_comp {a b : Scope mode} (s : Substitution Guard a b) :
    (identity b).comp s = s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.id_comp σ) (fun i => (f i).subst_id)
  | locked p σ f ih =>
    exact Environment.locked_ext ih (BlockShapeMap.id_comp σ) (fun i => (f i).subst_id)

@[simp] theorem comp_identity {a b : Scope mode} (s : Substitution Guard a b) :
    s.comp (identity a) = s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.comp_id σ) (fun _ => rfl)
  | locked p σ f ih => exact Environment.locked_ext ih (BlockShapeMap.comp_id σ) (fun _ => rfl)

theorem comp_assoc {a b c d : Scope mode} (u : Substitution Guard c d)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    (u.comp t).comp s = u.comp (t.comp s) := by
  induction s with
  | root σ f =>
    cases t with
    | root τ g =>
      cases u with
      | root υ h =>
        exact Environment.root_ext (BlockShapeMap.comp_assoc υ τ σ)
          (by intro i; simp only [variables_comp, Tm.subst_comp])
  | locked sp σ f ih =>
    cases t with
    | locked tp τ g =>
      cases u with
      | locked up υ h =>
        exact Environment.locked_ext (ih up tp) (BlockShapeMap.comp_assoc υ τ σ)
          (by intro i; simp only [variables_comp, Tm.subst_comp])

/-- The intermediate stack has the new block shapes and the original variable counts. -/
def shapeScope {a b : Scope mode} : Substitution Guard a b → Scope mode
  | .root (b := shapes) (n := n) _ _ => .root shapes n
  | .locked (letter := letter) (b := shapes) (n := n) p _ _ =>
      .locked (shapeScope p) letter shapes n

/-- The first factor replaces shape coordinates and retains ordinary variable positions. -/
def shapePart {a b : Scope mode} : (s : Substitution Guard a b) → Rename a s.shapeScope
  | .root shapes _ => .root shapes id
  | .locked p shapes _ => .locked (shapePart p) shapes id

/-- The second factor uses the original term images over identity shape components. -/
def termPart {a b : Scope mode} : (s : Substitution Guard a b) → Substitution Guard s.shapeScope b
  | .root (b := shapes) _ terms => .root (BlockShapeMap.identity shapes) terms
  | .locked (b := shapes) p _ terms =>
      .locked (termPart p) (BlockShapeMap.identity shapes) terms

omit [GuardAction Guard] in
theorem factor {a b : Scope mode} (s : Substitution Guard a b) : s.termPart.pre s.shapePart = s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.id_comp σ) (fun _ => rfl)
  | locked p σ f ih => exact Environment.locked_ext ih (BlockShapeMap.id_comp σ) (fun _ => rfl)

end Substitution

def Ty.reindex {a b : Scope mode} (tree : Ty IntervalExpr Guard a level)
    (map : Rename a b) : Ty IntervalExpr Guard b level :=
  tree.act (renameAction Guard) map

theorem Ty.subst_factor {a b : Scope mode} (tree : Ty IntervalExpr Guard a level)
    (s : Substitution Guard a b) :
    tree.subst s = (tree.reindex s.shapePart).subst s.termPart := by
  have h := tree.act_comp (preFusion Guard) s.termPart s.shapePart
  change tree.subst (s.termPart.pre s.shapePart) = (tree.reindex s.shapePart).subst s.termPart at h
  simpa only [Substitution.factor] using h

/-- Reindex ordinary images before performing the shape action followed by the term action. -/
theorem Ty.subst_mixed {a b c : Scope mode} (tree : Ty IntervalExpr Guard a level)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t =
      (tree.reindex (Substitution.post t s).shapePart).subst (Substitution.post t s).termPart :=
  (tree.act_comp (postFusion Guard) t s).symm.trans (tree.subst_factor (Substitution.post t s))

theorem Tm.subst_factor {a b : Scope mode} (tree : Tm IntervalExpr Guard a)
    (s : Substitution Guard a b) :
    tree.subst s = (tree.reindex s.shapePart).subst s.termPart := by
  have h := tree.act_comp (preFusion Guard) s.termPart s.shapePart
  change tree.subst (s.termPart.pre s.shapePart) = (tree.reindex s.shapePart).subst s.termPart at h
  simpa only [Substitution.factor] using h

/-- Reindex ordinary images before performing the shape action followed by the term action. -/
theorem Tm.subst_mixed {a b c : Scope mode} (tree : Tm IntervalExpr Guard a)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t =
      (tree.reindex (Substitution.post t s).shapePart).subst (Substitution.post t s).termPart :=
  (tree.act_comp (postFusion Guard) t s).symm.trans (tree.subst_factor (Substitution.post t s))

def Binder.reindex {a b : Scope mode} (tree : Binder IntervalExpr Guard a domainLevel bodyLevel)
    (map : Rename a b) : Binder IntervalExpr Guard b domainLevel bodyLevel :=
  tree.act (renameAction Guard) map

theorem Binder.subst_factor {a b : Scope mode} (tree : Binder IntervalExpr Guard a domainLevel bodyLevel)
    (s : Substitution Guard a b) :
    tree.subst s = (tree.reindex s.shapePart).subst s.termPart := by
  have h := tree.act_comp (preFusion Guard) s.termPart s.shapePart
  change tree.subst (s.termPart.pre s.shapePart) = (tree.reindex s.shapePart).subst s.termPart at h
  simpa only [Substitution.factor] using h

/-- Reindex ordinary images before performing the shape action followed by the term action. -/
theorem Binder.subst_mixed {a b c : Scope mode} (tree : Binder IntervalExpr Guard a domainLevel bodyLevel)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t =
      (tree.reindex (Substitution.post t s).shapePart).subst (Substitution.post t s).termPart :=
  (tree.act_comp (postFusion Guard) t s).symm.trans (tree.subst_factor (Substitution.post t s))

def Extension.reindex {a b : Scope .directed} (tree : Extension IntervalExpr Guard a arity level)
    (map : Rename a b) : Extension IntervalExpr Guard b arity level :=
  tree.act (renameAction Guard) map

theorem Extension.subst_factor {a b : Scope .directed} (tree : Extension IntervalExpr Guard a arity level)
    (s : Substitution Guard a b) :
    tree.subst s = (tree.reindex s.shapePart).subst s.termPart := by
  have h := tree.act_comp (preFusion Guard) s.termPart s.shapePart
  change tree.subst (s.termPart.pre s.shapePart) = (tree.reindex s.shapePart).subst s.termPart at h
  simpa only [Substitution.factor] using h

/-- Reindex ordinary images before performing the shape action followed by the term action. -/
theorem Extension.subst_mixed {a b c : Scope .directed} (tree : Extension IntervalExpr Guard a arity level)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t =
      (tree.reindex (Substitution.post t s).shapePart).subst (Substitution.post t s).termPart :=
  (tree.act_comp (postFusion Guard) t s).symm.trans (tree.subst_factor (Substitution.post t s))

def Patches.reindex {a b : Scope .directed} (tree : Patches IntervalExpr Guard a)
    (map : Rename a b) : Patches IntervalExpr Guard b :=
  tree.act (renameAction Guard) map

theorem Patches.subst_factor {a b : Scope .directed} (tree : Patches IntervalExpr Guard a)
    (s : Substitution Guard a b) :
    tree.subst s = (tree.reindex s.shapePart).subst s.termPart := by
  have h := tree.act_comp (preFusion Guard) s.termPart s.shapePart
  change tree.subst (s.termPart.pre s.shapePart) = (tree.reindex s.shapePart).subst s.termPart at h
  simpa only [Substitution.factor] using h

/-- Reindex ordinary images before performing the shape action followed by the term action. -/
theorem Patches.subst_mixed {a b c : Scope .directed} (tree : Patches IntervalExpr Guard a)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t =
      (tree.reindex (Substitution.post t s).shapePart).subst (Substitution.post t s).termPart :=
  (tree.act_comp (postFusion Guard) t s).symm.trans (tree.subst_factor (Substitution.post t s))

def Tag.reindex {a b : Scope .directed} (tree : Tag IntervalExpr Guard a)
    (map : Rename a b) : Tag IntervalExpr Guard b :=
  tree.act (renameAction Guard) map

theorem Tag.subst_factor {a b : Scope .directed} (tree : Tag IntervalExpr Guard a)
    (s : Substitution Guard a b) :
    tree.subst s = (tree.reindex s.shapePart).subst s.termPart := by
  have h := tree.act_comp (preFusion Guard) s.termPart s.shapePart
  change tree.subst (s.termPart.pre s.shapePart) = (tree.reindex s.shapePart).subst s.termPart at h
  simpa only [Substitution.factor] using h

/-- Reindex ordinary images before performing the shape action followed by the term action. -/
theorem Tag.subst_mixed {a b c : Scope .directed} (tree : Tag IntervalExpr Guard a)
    (t : Rename b c) (s : Substitution Guard a b) :
    (tree.subst s).reindex t =
      (tree.reindex (Substitution.post t s).shapePart).subst (Substitution.post t s).termPart :=
  (tree.act_comp (postFusion Guard) t s).symm.trans (tree.subst_factor (Substitution.post t s))

namespace Substitution

omit [GuardAction Guard] in
theorem pre_of_identity {a b : Scope mode} (s : Rename a b) :
    (identity b : Substitution Guard b b).pre s = ofRename s := by
  induction s with
  | root σ f => exact Environment.root_ext (BlockShapeMap.id_comp σ) (fun _ => rfl)
  | locked p σ f ih => exact Environment.locked_ext ih (BlockShapeMap.id_comp σ) (fun _ => rfl)

theorem pre_eq_comp {a b c : Scope mode} (t : Substitution Guard b c) (s : Rename a b) :
    t.pre s = t.comp (ofRename s) := by
  induction s with
  | root σ f => cases t; exact Environment.root_ext rfl (fun _ => rfl)
  | locked p σ f ih => cases t; exact Environment.locked_ext (ih _) rfl (fun _ => rfl)

end Substitution

theorem Ty.subst_ofRename {a b : Scope mode} (tree : Ty IntervalExpr Guard a level)
    (s : Rename a b) :
    tree.subst (Substitution.ofRename s) = tree.reindex s := by
  have h := tree.act_comp (preFusion Guard) (Substitution.identity b) s
  change tree.subst ((Substitution.identity b).pre s) =
    (tree.reindex s).subst (Substitution.identity b) at h
  simpa only [Substitution.pre_of_identity, Ty.subst_id] using h

theorem Tm.subst_ofRename {a b : Scope mode} (tree : Tm IntervalExpr Guard a)
    (s : Rename a b) :
    tree.subst (Substitution.ofRename s) = tree.reindex s := by
  have h := tree.act_comp (preFusion Guard) (Substitution.identity b) s
  change tree.subst ((Substitution.identity b).pre s) =
    (tree.reindex s).subst (Substitution.identity b) at h
  simpa only [Substitution.pre_of_identity, Tm.subst_id] using h

theorem Binder.subst_ofRename {a b : Scope mode} (tree : Binder IntervalExpr Guard a domainLevel bodyLevel)
    (s : Rename a b) :
    tree.subst (Substitution.ofRename s) = tree.reindex s := by
  have h := tree.act_comp (preFusion Guard) (Substitution.identity b) s
  change tree.subst ((Substitution.identity b).pre s) =
    (tree.reindex s).subst (Substitution.identity b) at h
  simpa only [Substitution.pre_of_identity, Binder.subst_id] using h

theorem Extension.subst_ofRename {a b : Scope .directed} (tree : Extension IntervalExpr Guard a arity level)
    (s : Rename a b) :
    tree.subst (Substitution.ofRename s) = tree.reindex s := by
  have h := tree.act_comp (preFusion Guard) (Substitution.identity b) s
  change tree.subst ((Substitution.identity b).pre s) =
    (tree.reindex s).subst (Substitution.identity b) at h
  simpa only [Substitution.pre_of_identity, Extension.subst_id] using h

theorem Patches.subst_ofRename {a b : Scope .directed} (tree : Patches IntervalExpr Guard a)
    (s : Rename a b) :
    tree.subst (Substitution.ofRename s) = tree.reindex s := by
  have h := tree.act_comp (preFusion Guard) (Substitution.identity b) s
  change tree.subst ((Substitution.identity b).pre s) =
    (tree.reindex s).subst (Substitution.identity b) at h
  simpa only [Substitution.pre_of_identity, Patches.subst_id] using h

theorem Tag.subst_ofRename {a b : Scope .directed} (tree : Tag IntervalExpr Guard a)
    (s : Rename a b) :
    tree.subst (Substitution.ofRename s) = tree.reindex s := by
  have h := tree.act_comp (preFusion Guard) (Substitution.identity b) s
  change tree.subst ((Substitution.identity b).pre s) =
    (tree.reindex s).subst (Substitution.identity b) at h
  simpa only [Substitution.pre_of_identity, Tag.subst_id] using h

namespace Substitution

theorem post_eq_comp {a b c : Scope mode} (t : Rename b c) (s : Substitution Guard a b) :
    post t s = (ofRename t).comp s := by
  induction s with
  | root σ f =>
    cases t
    exact Environment.root_ext rfl (by
      intro i
      simp only [post, Environment.zip_variables, variables_comp, Tm.subst_ofRename])
  | locked p σ f ih =>
    cases t
    exact Environment.locked_ext (ih _) rfl (by
      intro i
      simp only [post, Environment.zip_variables, variables_comp, Tm.subst_ofRename])

/-- Local ordinary weakening commutes with a lifted substitution. -/
theorem weakenTerm_square {a b : Scope mode} (s : Substitution Guard a b) :
    s.bind.comp (weakenTerm a) = (weakenTerm b).comp s := by
  simpa only [pre_eq_comp, post_eq_comp, weakenTerm] using pre_weakenTerm s

/-- Local shape weakening commutes with a lifted substitution. -/
theorem weakenShapes_square {a b : Scope .directed} (extra : Nat) (s : Substitution Guard a b) :
    (s.extendShapes extra).comp (weakenShapes a extra) = (weakenShapes b extra).comp s := by
  simpa only [pre_eq_comp, post_eq_comp, weakenShapes] using pre_weakenShapes extra s

/-- The local projection starts at the empty block with the same parent. -/
def freshInclusion (parent : Scope source) (letter : Lock source mode)
    (shapes : ShapeSize mode) (terms : Nat) :
    Substitution Guard (parent.freshChild letter) (.locked parent letter shapes terms) :=
  .locked (identity parent) (BlockShapeMap.emptyTo shapes) Fin.elim0

omit [GuardAction Guard] in
@[simp] theorem parent_freshChild {a b : Scope mode} (s : Substitution Guard a b)
    (letter : Lock mode child) : (s.freshChild letter).parent = s := rfl

/-- On a locked stack, local weakening from the fresh child uses the parent substitution. -/
theorem freshInclusion_square {p q : Scope source} {letter : Lock source mode}
    {a b : ShapeSize mode} {n m : Nat}
    (s : Substitution Guard (.locked p letter a n) (.locked q letter b m)) :
    s.comp (freshInclusion p letter a n) =
      (freshInclusion q letter b m (Guard := Guard)).comp (s.parent.freshChild letter) := by
  cases s with
  | locked parentMap shapes terms =>
    cases a <;> cases b
    · exact Environment.locked_ext ((comp_identity parentMap).trans (identity_comp parentMap).symm)
        rfl (fun i => i.elim0)
    · exact Environment.locked_ext ((comp_identity parentMap).trans (identity_comp parentMap).symm)
        (funext fun i => i.elim0) (fun i => i.elim0)

omit [GuardAction Guard] in
@[simp] theorem variables_single_bound {a : Scope mode} (term : Tm IntervalExpr Guard a) :
    (single term).variables a.bound = term := by
  cases a <;> dsimp only [single, Environment.variables, Scope.bound, Scope.terms, Fin.cast]
    <;> exact Fin.lastCases_last

omit [GuardAction Guard] in
@[simp] theorem variables_single_earlier {a : Scope mode} (term : Tm IntervalExpr Guard a) (i : Fin a.terms) :
    (single term).variables (a.earlier i) = .var i := by
  cases a <;> dsimp only [single, Environment.variables, Scope.earlier, Scope.terms, Fin.cast]
    <;> exact Fin.lastCases_castSucc i

omit [GuardAction Guard] in
private theorem single_weakenTerm {a : Scope mode} (term : Tm IntervalExpr Guard a) :
    (single term).pre (Rename.weakenTerm a) = identity a := by
  have h i : ((single term).pre (Rename.weakenTerm a)).variables i = (identity a).variables i := by
    simp only [pre, Environment.zip_variables, Rename.variables_weakenTerm, variables_single_earlier,
      variables_identity]
  cases a
  · exact Environment.root_ext (BlockShapeMap.id_comp _) h
  · exact Environment.locked_ext (pre_identity _) (BlockShapeMap.id_comp _) h

/-- Substituting into a binder instance reindexes its argument before insertion. -/
theorem single_square {a b : Scope mode} (s : Substitution Guard a b) (term : Tm IntervalExpr Guard a) :
    s.comp (single term) = (single (term.subst s)).comp s.bind := by
  have images i : (s.comp (single term)).variables i =
      ((single (term.subst s)).comp s.bind).variables i := by
    refine a.bindCases (motive := fun i => (s.comp (single term)).variables i =
      ((single (term.subst s)).comp s.bind).variables i) ?_ (fun j => ?_) i
    · simp only [variables_comp, variables_single_bound, variables_bind_bound, Tm.subst_var]
    · simp only [variables_comp, variables_single_earlier, variables_bind_earlier, Tm.subst_var,
        Tm.subst_reindex, single_weakenTerm, Tm.subst_id]
  cases s with
  | root σ f =>
    exact Environment.root_ext ((BlockShapeMap.comp_id σ).trans (BlockShapeMap.id_comp σ).symm) images
  | locked p σ f =>
    exact Environment.locked_ext ((comp_identity p).trans (identity_comp p).symm)
      ((BlockShapeMap.comp_id σ).trans (BlockShapeMap.id_comp σ).symm) images

end Substitution

namespace Substitution

omit [GuardAction Guard] in
@[simp] theorem variables_insertShapes {a : Scope .directed} (extra : Nat)
    (tuple : ShapeTuple a.coords extra) (i : Fin a.terms) :
    (insertShapes (Guard := Guard) (scope := a) extra tuple).variables (a.shapeEarlier extra i) =
      .var i := by
  cases a <;> cases ‹ShapeSize .directed› <;> rfl

omit [GuardAction Guard] in
private theorem insertShapes_weakenShapes {a : Scope .directed} (extra : Nat)
    (tuple : ShapeTuple a.coords extra) :
    (insertShapes (scope := a) extra tuple).pre (Rename.weakenShapes a extra) =
      (identity a : Substitution Guard a a) := by
  have term i : ((insertShapes (scope := a) extra tuple).pre (Rename.weakenShapes a extra)).variables i =
      (identity a : Substitution Guard a a).variables i := by
    simp only [pre, Environment.zip_variables, Rename.variables_weakenShapes, variables_insertShapes,
      variables_identity]
  cases a with
  | root shapes _ =>
    cases shapes
    exact Environment.root_ext (ShapeTuple.insert_weaken tuple) term
  | locked _ _ shapes _ =>
    cases shapes
    exact Environment.locked_ext (pre_identity _) (ShapeTuple.insert_weaken tuple) term

/-- Substituting into a shape instance reindexes its tuple before insertion. -/
theorem insertShapes_square {a b : Scope .directed} (s : Substitution Guard a b) (extra : Nat)
    (tuple : ShapeTuple a.coords extra) :
    s.comp (insertShapes (scope := a) extra tuple) =
      (insertShapes (scope := b) extra (s.shapeTuple.comp tuple)).comp (s.extendShapes extra) := by
  have term i : (s.comp (insertShapes (scope := a) extra tuple)).variables i =
      ((insertShapes (scope := b) extra (s.shapeTuple.comp tuple)).comp (s.extendShapes extra)).variables i := by
    let j : Fin a.terms := i.cast (a.terms_extendShapes extra)
    have h : a.shapeEarlier extra j = i := by simp [Scope.shapeEarlier, j]
    rw [← h]
    simp only [variables_comp, variables_insertShapes, variables_extendShapes, Tm.subst_var,
      Tm.subst_reindex, insertShapes_weakenShapes, Tm.subst_id]
  cases s with
  | root σ f =>
    repeat cases ‹ShapeSize .directed›
    exact Environment.root_ext (ShapeTuple.insert_square σ tuple) term
  | locked p σ f =>
    repeat cases ‹ShapeSize .directed›
    exact Environment.locked_ext ((comp_identity p).trans (identity_comp p).symm)
      (ShapeTuple.insert_square σ tuple) term

end Substitution

namespace TermRename

/-- Regard the mounted term-only renaming as a map with identity shape components. -/
def asRename {a b : Scope mode} : TermRename a b → Rename a b
  | .root (shapes := shapes) f => .root (BlockShapeMap.identity shapes) f
  | .locked (shapes := shapes) p f => .locked (asRename p) (BlockShapeMap.identity shapes) f

@[simp] theorem asRename_variables {a b : Scope mode} (map : TermRename a b) (i : Fin a.terms) :
    map.asRename.variables i = map.variables i := by cases map <;> rfl

@[simp] theorem asRename_identity (a : Scope mode) : (identity a).asRename = Rename.identity a := by
  induction a with
  | root _ _ => rfl
  | locked p letter shapes n ih =>
    exact Environment.locked_ext ih rfl (fun _ => rfl)

private theorem root_bindVariables {shapes : ShapeSize mode} (f : Fin n → Fin m) (i : Fin (n + 1)) :
    (TermRename.root (shapes := shapes) f).bind.variables i = bindVariables f i := by
  refine Fin.lastCases (motive := fun i =>
    (TermRename.root (shapes := shapes) f).bind.variables i = bindVariables f i) ?_ (fun j => ?_) i
  · change (if h : n < n then (f ⟨n, h⟩).castSucc else Fin.last m) = bindVariables f (Fin.last n)
    simp [bindVariables]
  · change (if h : j.val < n then (f ⟨j.val, h⟩).castSucc else
      Eq.rec (motive := fun _ _ => Fin (m + 1)) (Fin.last m)
        (Nat.le_antisymm (Nat.le_of_lt_succ j.castSucc.isLt) (Nat.le_of_not_lt h)).symm) =
      bindVariables f j.castSucc
    rw [dite_eq_left (show j.val < n from j.isLt)]
    exact (@Fin.lastCases_castSucc n (fun _ => Fin (m + 1)) (Fin.last m)
      (fun i => (f i).castSucc) j).symm

@[simp] theorem asRename_bind {a b : Scope mode} (map : TermRename a b) :
    map.bind.asRename = map.asRename.bind := by
  cases map with
  | root f =>
    refine Environment.root_ext ?_ ?_
    · rfl
    intro i
    dsimp only [TermRename.bind, asRename, Rename.bind, Environment.variables]
    simpa only [TermRename.bind, TermRename.variables, Scope.bind, Scope.withTerms, Scope.terms] using
      (root_bindVariables (shapes := ShapeSize.flat) f i)
  | locked p f =>
    refine Environment.locked_ext ?_ ?_ ?_
    · rfl
    · rfl
    intro i
    dsimp only [TermRename.bind, asRename, Rename.bind, Environment.variables]
    simpa only [TermRename.bind, TermRename.variables, Scope.bind, Scope.withTerms, Scope.terms] using
      (root_bindVariables (shapes := ShapeSize.flat) f i)

@[simp] theorem asRename_extendShapes {a b : Scope .directed} (map : TermRename a b) (extra : Nat) :
    (map.extendShapes extra).asRename = map.asRename.extendShapes extra := by
  cases map with
  | root f =>
    cases ‹ShapeSize .directed›
    exact Environment.root_ext (ShapeTuple.extend_id _ _).symm (fun _ => rfl)
  | locked p f =>
    cases ‹ShapeSize .directed›
    exact Environment.locked_ext rfl (ShapeTuple.extend_id _ _).symm (fun _ => rfl)

@[simp] theorem asRename_freshChild {a b : Scope mode} (map : TermRename a b) (letter : Lock mode child) :
    (map.freshChild letter).asRename = map.asRename.freshChild letter :=
  Environment.locked_ext rfl rfl (fun i => i.elim0)

omit [GuardAction Guard] in
@[simp] theorem asRename_prefixInclusion (a : Scope mode) (n : Nat) (h : n ≤ a.terms) :
    Substitution.ofRename (prefixInclusion a n h).asRename = Substitution.prefixInclusion (Guard := Guard) a n h := by
  cases a with
  | root _ _ => rfl
  | locked p letter shapes terms =>
    exact Environment.locked_ext (congrArg Substitution.ofRename (asRename_identity p)) rfl (fun _ => rfl)

private theorem subst_asRename_shapeSlot {a b : Scope .directed} (map : TermRename a b)
    (Data : Nat → Type) (sub : {m k : Nat} → ShapeTuple m k → Data k → Data m)
    (sub_id : ∀ {k} (x : Data k), sub (ShapeTuple.id k) x = x) (x : Data a.coords) :
    sub map.asRename.shapeTuple x = map.shapeSlot Data x := by
  cases map <;> cases ‹ShapeSize .directed› <;> exact sub_id x

end TermRename

omit [GuardAction Guard] in
private theorem renameAction_bind {a b : Scope mode} (map : Rename a b) :
    (renameAction Guard).bind map = map.bind := rfl

omit [GuardAction Guard] in
private theorem renameAction_extend {a b : Scope .directed} (map : Rename a b) (extra : Nat) :
    (renameAction Guard).extend extra map = map.extendShapes extra := rfl

mutual

private theorem Ty.act_termRename :
    {mode : Mode} → {a b : Scope mode} → {level : Nat} →
    (tree : Ty IntervalExpr Guard a level) →
    (map : TermRename a b) → tree.act (renameAction Guard) map.asRename = tree.rename map
  | _, _, _, _, .unit, _ => rfl
  | _, _, _, _, .marked, _ => rfl
  | _, _, _, _, .family term, _ => by
    simp only [Ty.act, Ty.rename, Tm.act_termRename]
  | _, _, _, _, .pi binder, _ => by
    simp only [Ty.act, Ty.rename, Binder.act_termRename]
  | _, _, _, _, .sigma binder, _ => by
    simp only [Ty.act, Ty.rename, Binder.act_termRename]
  | _, _, _, _, .identity type left right, _ => by
    simp only [Ty.act, Ty.rename, Ty.act_termRename, Tm.act_termRename]
  | _, _, _, _, .modal letter type, _ => by
    simp only [Ty.act, Ty.rename, ← TermRename.asRename_freshChild, Ty.act_termRename]
  | _, _, _, _, .universe _, _ => rfl
  | _, _, _, _, .el _ term, _ => by
    simp only [Ty.act, Ty.rename, Tm.act_termRename]
  | _, _, _, _, .lift type, _ => by
    simp only [Ty.act, Ty.rename, Ty.act_termRename]
  | _, _, _, _, .extension label, _ => by
    simp only [Ty.act, Ty.rename, Extension.act_termRename]
termination_by structural _ _ _ _ tree _ => tree

private theorem Binder.act_termRename :
    {mode : Mode} → {a b : Scope mode} → {domainLevel bodyLevel : Nat} →
    (tree : Binder IntervalExpr Guard a domainLevel bodyLevel) →
    (map : TermRename a b) → tree.act (renameAction Guard) map.asRename = tree.rename map
  | _, _, _, _, _, .mk domain body, _ => by
    simp only [Binder.act, Binder.rename, renameAction_bind, ← TermRename.asRename_bind, Ty.act_termRename]
termination_by structural _ _ _ _ _ tree _ => tree

private theorem Tm.act_termRename :
    {mode : Mode} → {a b : Scope mode} →
    (tree : Tm IntervalExpr Guard a) →
    (map : TermRename a b) → tree.act (renameAction Guard) map.asRename = tree.rename map
  | _, _, _, .var index, map => by
    exact congrArg Tm.var (map.asRename_variables index)
  | _, _, _, .star, _ => rfl
  | _, _, _, .line point, map => by
    exact congrArg Tm.line (map.subst_asRename_shapeSlot IntervalExpr IntervalExpr.subst
      IntervalExpr.subst_id point)
  | _, _, _, .lam binder body, _ => by
    simp only [Tm.act, Tm.rename, renameAction_bind, ← TermRename.asRename_bind,
      Binder.act_termRename, Tm.act_termRename]
  | _, _, _, .app binder fn arg, _ => by
    simp only [Tm.act, Tm.rename, Binder.act_termRename, Tm.act_termRename]
  | _, _, _, .pair binder first second, _ => by
    simp only [Tm.act, Tm.rename, Binder.act_termRename, Tm.act_termRename]
  | _, _, _, .fst binder pair, _ => by
    simp only [Tm.act, Tm.rename, Binder.act_termRename, Tm.act_termRename]
  | _, _, _, .snd binder pair, _ => by
    simp only [Tm.act, Tm.rename, Binder.act_termRename, Tm.act_termRename]
  | _, _, _, .refl type point, _ => by
    simp only [Tm.act, Tm.rename, Ty.act_termRename, Tm.act_termRename]
  | _, _, _, .j type point motive reflCase endpoint path, _ => by
    simp only [Tm.act, Tm.rename, renameAction_bind, ← TermRename.asRename_bind,
      Ty.act_termRename, Tm.act_termRename]
  | _, _, _, .box letter type term, _ => by
    simp only [Tm.act, Tm.rename, ← TermRename.asRename_freshChild, Ty.act_termRename, Tm.act_termRename]
  | _, _, _, .openBox letter type term, map => by
    cases map with
    | locked parentMap variables =>
      change Tm.openBox letter (type.act (renameAction Guard) (parentMap.asRename.freshChild letter))
          (term.act (renameAction Guard) parentMap.asRename) =
        Tm.openBox letter (type.rename (parentMap.freshChild letter)) (term.rename parentMap)
      rw [← TermRename.asRename_freshChild, Ty.act_termRename type, Tm.act_termRename term]
  | _, _, _, .quote type, _ => by
    simp only [Tm.act, Tm.rename, Ty.act_termRename]
  | _, _, _, .up type term, _ => by
    simp only [Tm.act, Tm.rename, Ty.act_termRename, Tm.act_termRename]
  | _, _, _, .down type term, _ => by
    simp only [Tm.act, Tm.rename, Ty.act_termRename, Tm.act_termRename]
  | _, _, _, .abs label body, _ => by
    simp only [Tm.act, Tm.rename, renameAction_extend, ← TermRename.asRename_extendShapes,
      Extension.act_termRename, Tm.act_termRename]
  | _, _, _, .eval label term tuple, map => by
    simp only [Tm.act, Tm.rename,
      Extension.act_termRename, Tm.act_termRename]
    rw [map.subst_asRename_shapeSlot (fun k => Fin _ → IntervalExpr k)
      (fun σ xs i => (xs i).subst σ) (fun xs => funext fun i => (xs i).subst_id) tuple]
termination_by structural _ _ _ tree _ => tree

private theorem Extension.act_termRename :
    {a b : Scope .directed} → {arity level : Nat} →
    (tree : Extension IntervalExpr Guard a arity level) →
    (map : TermRename a b) → tree.act (renameAction Guard) map.asRename = tree.rename map
  | _, _, _, _, .mk k guard body patches tag, map => by
    simp only [Extension.act, Extension.rename, renameAction_extend,
      ← TermRename.asRename_extendShapes,
      Ty.act_termRename, Patches.act_termRename, Tag.act_termRename]
    rw [(map.extendShapes k).subst_asRename_shapeSlot Guard GuardAction.subst GuardAction.subst_id]
termination_by structural _ _ _ _ tree _ => tree

private theorem Patches.act_termRename :
    {a b : Scope .directed} →
    (tree : Patches IntervalExpr Guard a) →
    (map : TermRename a b) → tree.act (renameAction Guard) map.asRename = tree.rename map
  | _, _, .nil, _ => rfl
  | _, _, .cons face body tail, map => by
    simp only [Patches.act, Patches.rename,
      Tm.act_termRename, Patches.act_termRename]
    rw [map.subst_asRename_shapeSlot Guard GuardAction.subst GuardAction.subst_id]
termination_by structural _ _ tree _ => tree

private theorem Tag.act_termRename :
    {a b : Scope .directed} →
    (tree : Tag IntervalExpr Guard a) →
    (map : TermRename a b) → tree.act (renameAction Guard) map.asRename = tree.rename map
  | _, _, .plain, _ => rfl
  | _, _, .fixed observer, _ => by
    simp only [Tag.act, Tag.rename, renameAction_bind, ← TermRename.asRename_bind, Tm.act_termRename]
  | _, _, .moving observer, _ => by
    simp only [Tag.act, Tag.rename, renameAction_bind, ← TermRename.asRename_bind, Tm.act_termRename]
termination_by structural _ _ tree _ => tree

end

theorem Ty.reindex_termRename {a b : Scope mode} (tree : Ty IntervalExpr Guard a level)
    (map : TermRename a b) : tree.reindex map.asRename = tree.rename map :=
  tree.act_termRename map

/-- The mounted active lookup is prefix lookup followed by the raw local projection. -/
theorem Context.lookup_subst_prefix {a : Scope mode} (ctx : Context IntervalExpr Guard a)
    (i : Fin a.terms) :
    ctx.lookup i =
      ⟨(ctx.lookupPrefix i).level, (ctx.lookupPrefix i).type.subst
        (Substitution.prefixInclusion a i.val (Nat.le_of_lt i.isLt))⟩ := by
  unfold Context.lookup
  rw [← TermRename.asRename_prefixInclusion, Ty.subst_ofRename, Ty.reindex_termRename]

/-- A body instantiated at an ordinary argument commutes with raw substitution. -/
theorem Ty.subst_single {a b : Scope mode} (body : Ty IntervalExpr Guard a.bind level)
    (s : Substitution Guard a b) (argument : Tm IntervalExpr Guard a) :
    (body.subst (Substitution.single argument)).subst s =
      (body.subst s.bind).subst (Substitution.single (argument.subst s)) := by
  rw [← Ty.subst_comp, ← Ty.subst_comp, Substitution.single_square]

theorem Tm.subst_single {a b : Scope mode} (body : Tm IntervalExpr Guard a.bind)
    (s : Substitution Guard a b) (argument : Tm IntervalExpr Guard a) :
    (body.subst (Substitution.single argument)).subst s =
      (body.subst s.bind).subst (Substitution.single (argument.subst s)) := by
  rw [← Tm.subst_comp, ← Tm.subst_comp, Substitution.single_square]

/-- A family instantiated on a shape tuple commutes with raw substitution. -/
theorem Ty.subst_insertShapes {a b : Scope .directed} (extra : Nat)
    (body : Ty IntervalExpr Guard (a.extendShapes extra) level)
    (s : Substitution Guard a b) (tuple : ShapeTuple a.coords extra) :
    (body.subst (Substitution.insertShapes extra tuple)).subst s =
      (body.subst (s.extendShapes extra)).subst
        (Substitution.insertShapes extra (s.shapeTuple.comp tuple)) := by
  rw [← Ty.subst_comp, ← Ty.subst_comp, Substitution.insertShapes_square]

theorem Tm.subst_insertShapes {a b : Scope .directed} (extra : Nat)
    (body : Tm IntervalExpr Guard (a.extendShapes extra))
    (s : Substitution Guard a b) (tuple : ShapeTuple a.coords extra) :
    (body.subst (Substitution.insertShapes extra tuple)).subst s =
      (body.subst (s.extendShapes extra)).subst
        (Substitution.insertShapes extra (s.shapeTuple.comp tuple)) := by
  rw [← Tm.subst_comp, ← Tm.subst_comp, Substitution.insertShapes_square]

/-- Specified coercions transport both endpoints and retain their body variable. -/
def Coercion.subst {a b : Scope mode} (map : Coercion IntervalExpr Guard a sourceLevel targetLevel)
    (s : Substitution Guard a b) : Coercion IntervalExpr Guard b sourceLevel targetLevel :=
  ⟨map.domain.subst s, map.codomain.subst s, map.body.subst s.bind⟩

@[simp] theorem Coercion.subst_id {a : Scope mode}
    (map : Coercion IntervalExpr Guard a sourceLevel targetLevel) :
    map.subst (Substitution.identity a) = map := by
  cases map
  simp [Coercion.subst]

theorem Coercion.subst_comp {a b c : Scope mode}
    (map : Coercion IntervalExpr Guard a sourceLevel targetLevel)
    (t : Substitution Guard b c) (s : Substitution Guard a b) :
    map.subst (t.comp s) = (map.subst s).subst t := by
  simp only [Coercion.subst, Ty.subst_comp, Substitution.bind_comp, Tm.subst_comp]

end RzkCore.C1
