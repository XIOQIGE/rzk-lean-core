/-!
# Scoped syntax of C1

This is the expanded object grammar of Phase III C1, specification
`8c97f8ab716bc372`. Indices track the shape arity, ordinary variables of
each block, and lock history. Guards live in the context or the extension
label. Formation, restriction entailment, and evidence for typing, overlaps
and safety belong to the judgments on this syntax.
-/

namespace RzkCore.C1

inductive Mode where
  | flat
  | directed
  deriving DecidableEq, Repr

/-- The four letters act on a context from the left. -/
inductive Lock : Mode → Mode → Type where
  | C : Lock .flat .directed
  | H : Lock .directed .flat
  | Q : Lock .directed .flat
  | R : Lock .directed .directed
  deriving DecidableEq, Repr

inductive ShapeSize : Mode → Type where
  | flat : ShapeSize .flat
  | directed (arity : Nat) : ShapeSize .directed
  deriving DecidableEq, Repr

def ShapeSize.empty : (mode : Mode) → ShapeSize mode
  | .flat => .flat
  | .directed => .directed 0

/-- The scope remembers each block's sizes. Ordinary variables use local de Bruijn levels. -/
inductive Scope : Mode → Type where
  | root (shapes : ShapeSize mode) (terms : Nat) : Scope mode
  | locked (parent : Scope source) (letter : Lock source mode)
      (shapes : ShapeSize mode) (terms : Nat) : Scope mode

namespace Scope

def terms : Scope mode → Nat
  | .root _ terms | .locked _ _ _ terms => terms

def withTerms : Scope mode → Nat → Scope mode
  | .root shapes _, terms => .root shapes terms
  | .locked parent letter shapes _, terms => .locked parent letter shapes terms

def bind (scope : Scope mode) : Scope mode :=
  scope.withTerms (scope.terms + 1)

def freshChild (parent : Scope source) (letter : Lock source target) : Scope target :=
  .locked parent letter (ShapeSize.empty target) 0

def coords : Scope .directed → Nat
  | .root (.directed arity) _ | .locked _ _ (.directed arity) _ => arity

def extendShapes : Scope .directed → Nat → Scope .directed
  | .root (.directed arity) terms, extra => .root (.directed (arity + extra)) terms
  | .locked parent letter (.directed arity) terms, extra =>
      .locked parent letter (.directed (arity + extra)) terms

@[simp] theorem terms_withTerms (scope : Scope mode) (count : Nat) :
    (scope.withTerms count).terms = count := by cases scope <;> rfl

@[simp] theorem withTerms_terms (scope : Scope mode) :
    scope.withTerms scope.terms = scope := by cases scope <;> rfl

@[simp] theorem coords_extendShapes (scope : Scope .directed) (extra : Nat) :
    (scope.extendShapes extra).coords = scope.coords + extra := by
  cases scope with
  | root shapes _ | locked _ _ shapes _ => cases shapes <;> rfl

end Scope

/-- Split a position in a snoc list without traversing its predecessors. -/
private def withLast {terms : Nat} {motive : Nat → Sort u}
    (last : motive terms) (earlier : (i : Fin terms) → motive i.val)
    (index : Fin (terms + 1)) : motive index.val :=
  if h : index.val < terms then earlier ⟨index.val, h⟩
  else (Nat.le_antisymm (Nat.le_of_lt_succ index.isLt) (Nat.le_of_not_lt h)).symm ▸ last

/-- A term renaming acts blockwise, preserving shapes and the lock word. -/
inductive TermRename : {mode : Mode} → Scope mode → Scope mode → Type where
  | root (variables : Fin terms → Fin terms') :
      TermRename (.root shapes terms) (.root shapes terms')
  | locked (parentMap : TermRename parent parent') (variables : Fin terms → Fin terms') :
      TermRename (.locked parent letter shapes terms) (.locked parent' letter shapes terms')

namespace TermRename

def identity : (scope : Scope mode) → TermRename scope scope
  | .root _ _ => .root id
  | .locked parent _ _ _ => .locked (identity parent) id

def variables : TermRename source target → Fin source.terms → Fin target.terms
  | .root variables | .locked _ variables => variables

private def bindVariables (variables : Fin terms → Fin terms') : Fin (terms + 1) → Fin (terms' + 1) :=
  withLast (motive := fun _ => Fin (terms' + 1)) (Fin.last terms') (fun i => (variables i).castSucc)

def bind : TermRename source target → TermRename source.bind target.bind
  | .root variables => .root (bindVariables variables)
  | .locked parentMap variables => .locked parentMap (bindVariables variables)

def freshChild {source target : Scope mode} (map : TermRename source target)
    (letter : Lock mode child) :
    TermRename (source.freshChild letter) (target.freshChild letter) :=
  .locked map id

def extendShapes (extra : Nat) {source target : Scope .directed} :
    TermRename source target → TermRename (source.extendShapes extra) (target.extendShapes extra)
  | .root (shapes := .directed _) variables => .root variables
  | .locked (shapes := .directed _) parentMap variables => .locked parentMap variables

/-- Transport a shape slot unchanged along a term map. -/
def shapeSlot (Data : Nat → Type) {source target : Scope .directed} :
    TermRename source target → Data source.coords → Data target.coords
  | .root (shapes := .directed _) _, data => data
  | .locked (shapes := .directed _) _ _, data => data

/-- The inclusion from a prefix adds only later terms in the active block. -/
def prefixInclusion (scope : Scope mode) (prefixTerms : Nat) (h : prefixTerms ≤ scope.terms) :
    TermRename (scope.withTerms prefixTerms) scope :=
  match scope with
  | .root _ _ => .root (Fin.castLE h)
  | .locked parent _ _ _ => .locked (identity parent) (Fin.castLE h)

end TermRename

section
variable (Interval Guard : Nat → Type)

mutual

/-- Type trees with explicit natural levels. A formation proof is separate. -/
inductive Ty : {mode : Mode} → Scope mode → Nat → Type where
  | unit : Ty scope 0
  | marked : Ty (scope : Scope .directed) 0
  | family : Tm (scope : Scope .directed) → Ty scope 0
  | pi : Binder scope domainLevel bodyLevel → Ty scope (max domainLevel bodyLevel)
  | sigma : Binder scope domainLevel bodyLevel → Ty scope (max domainLevel bodyLevel)
  | identity (carrier : Ty scope level) (left right : Tm scope) : Ty scope level
  | modal (letter : Lock source target) : Ty (scope.freshChild letter) level → Ty scope level
  | universe (level : Nat) : Ty scope (level + 1)
  | el (level : Nat) : Tm scope → Ty scope level
  | lift : Ty scope level → Ty scope (level + 1)
  | extension : Extension scope arity level → Ty scope level

/-- The full domain and family label shared by dependent product and sum rules. -/
inductive Binder : Scope mode → Nat → Nat → Type where
  | mk (domain : Ty scope domainLevel) (body : Ty scope.bind bodyLevel) :
      Binder scope domainLevel bodyLevel

/-- Term trees, including the formation labels on introductions and eliminations. -/
inductive Tm : {mode : Mode} → Scope mode → Type where
  | var : Fin scope.terms → Tm scope
  | star : Tm scope
  | line : Interval scope.coords → Tm (scope : Scope .directed)
  | lam : Binder scope domainLevel bodyLevel → Tm scope.bind → Tm scope
  | app : Binder scope domainLevel bodyLevel → Tm scope → Tm scope → Tm scope
  | pair : Binder scope domainLevel bodyLevel → Tm scope → Tm scope → Tm scope
  | fst : Binder scope domainLevel bodyLevel → Tm scope → Tm scope
  | snd : Binder scope domainLevel bodyLevel → Tm scope → Tm scope
  | refl : Ty scope level → Tm scope → Tm scope
  /-- The motive binds the endpoint, then the path from the specified base point. -/
  | j (carrier : Ty scope level) (basePoint : Tm scope)
      (motive : Ty scope.bind.bind motiveLevel) (reflCase endpoint path : Tm scope) : Tm scope
  | box (letter : Lock source target) :
      Ty (scope.freshChild letter) level → Tm (scope.freshChild letter) → Tm scope
  /-- The annotation is in the fresh child and the operand is in its parent.
  The result can occur under an arbitrary local shape and term suffix. -/
  | openBox (letter : Lock source target) (annotation : Ty (parent.freshChild letter) level)
      (operand : Tm parent) : Tm (.locked parent letter shapes terms)
  | quote : Ty scope level → Tm scope
  | up : Ty scope level → Tm scope → Tm scope
  | down : Ty scope level → Tm scope → Tm scope
  | abs : Extension scope arity level → Tm (scope.extendShapes arity) → Tm scope
  | eval : Extension scope arity level → Tm scope → (Fin arity → Interval scope.coords) → Tm scope

/-- A directed extension label retains its ordered patches and observation tag. -/
inductive Extension : Scope .directed → Nat → Nat → Type where
  | mk (arity : Nat) (guard : Guard (scope.extendShapes arity).coords)
      (body : Ty (scope.extendShapes arity) level) (patches : Patches (scope.extendShapes arity))
      (tag : Tag (scope.extendShapes arity)) : Extension scope arity level

/-- Patches are ordered; each body is read under the domain restricted by its guard. -/
inductive Patches : Scope .directed → Type where
  | nil : Patches scope
  | cons (face : Guard scope.coords) (body : Tm scope) (remaining : Patches scope) : Patches scope

/-- A marked observer has one extra ordinary variable for the displayed value. -/
inductive Tag : Scope .directed → Type where
  | plain : Tag scope
  | fixed : Tm scope.bind → Tag scope
  | moving : Tm scope.bind → Tag scope

end

variable {Interval Guard}

mutual

/-- Apply a blockwise term renaming to every slot of a type. -/
def Ty.rename : {mode : Mode} → {scope target : Scope mode} → {level : Nat} →
    TermRename scope target → Ty Interval Guard scope level → Ty Interval Guard target level
  | _, _, _, _, _, .unit => .unit
  | _, _, _, _, _, .marked => .marked
  | _, _, _, _, map, .family term => .family (term.rename map)
  | _, _, _, _, map, .pi binder => .pi (binder.rename map)
  | _, _, _, _, map, .sigma binder => .sigma (binder.rename map)
  | _, _, _, _, map, .identity type left right =>
      .identity (type.rename map) (left.rename map) (right.rename map)
  | _, _, _, _, map, .modal letter type => .modal letter (type.rename (map.freshChild letter))
  | _, _, _, _, _, .universe level => .universe level
  | _, _, _, _, map, .el level term => .el level (term.rename map)
  | _, _, _, _, map, .lift type => .lift (type.rename map)
  | _, _, _, _, map, .extension label => .extension (label.rename map)

def Binder.rename {scope target : Scope mode} (map : TermRename scope target) :
    Binder Interval Guard scope domainLevel bodyLevel →
      Binder Interval Guard target domainLevel bodyLevel
  | .mk domain body => .mk (domain.rename map) (body.rename map.bind)

def Tm.rename : {mode : Mode} → {scope target : Scope mode} →
    TermRename scope target → Tm Interval Guard scope → Tm Interval Guard target
  | _, _, _, map, .var index => .var (map.variables index)
  | _, _, _, _, .star => .star
  | _, _, _, map, .line point => .line (map.shapeSlot Interval point)
  | _, _, _, map, .lam binder body => .lam (binder.rename map) (body.rename map.bind)
  | _, _, _, map, .app binder fn arg => .app (binder.rename map) (fn.rename map) (arg.rename map)
  | _, _, _, map, .pair binder fst snd => .pair (binder.rename map) (fst.rename map) (snd.rename map)
  | _, _, _, map, .fst binder pair => .fst (binder.rename map) (pair.rename map)
  | _, _, _, map, .snd binder pair => .snd (binder.rename map) (pair.rename map)
  | _, _, _, map, .refl type point => .refl (type.rename map) (point.rename map)
  | _, _, _, map, .j type point motive reflCase endpoint path =>
      .j (type.rename map) (point.rename map) (motive.rename map.bind.bind)
        (reflCase.rename map) (endpoint.rename map) (path.rename map)
  | _, _, _, map, .box letter type body =>
      .box letter (type.rename (map.freshChild letter)) (body.rename (map.freshChild letter))
  | _, _, _, .locked parentMap _, .openBox letter type term =>
      .openBox letter (type.rename (parentMap.freshChild letter)) (term.rename parentMap)
  | _, _, _, map, .quote type => .quote (type.rename map)
  | _, _, _, map, .up type term => .up (type.rename map) (term.rename map)
  | _, _, _, map, .down type term => .down (type.rename map) (term.rename map)
  | _, _, _, map, .abs label body => .abs (label.rename map) (body.rename (map.extendShapes _))
  | _, _, _, map, .eval label term tuple =>
      .eval (label.rename map) (term.rename map)
        (map.shapeSlot (fun arity => Fin _ → Interval arity) tuple)

def Extension.rename {scope target : Scope .directed} (map : TermRename scope target) :
    Extension Interval Guard scope arity level → Extension Interval Guard target arity level
  | .mk arity guard body patches tag =>
      let domainMap := map.extendShapes arity
      .mk arity (domainMap.shapeSlot Guard guard) (body.rename domainMap)
        (patches.rename domainMap) (tag.rename domainMap)

def Patches.rename {scope target : Scope .directed} (map : TermRename scope target) :
    Patches Interval Guard scope → Patches Interval Guard target
  | .nil => .nil
  | .cons face body tail =>
      .cons (map.shapeSlot Guard face) (body.rename map) (tail.rename map)

def Tag.rename {scope target : Scope .directed} (map : TermRename scope target) :
    Tag Interval Guard scope → Tag Interval Guard target
  | .plain => .plain
  | .fixed observer => .fixed (observer.rename map.bind)
  | .moving observer => .moving (observer.rename map.bind)

end

/-- Opening transports the annotation along the fresh child of the parent map, and the
operand along the parent map itself. The renaming of local variables is unused here. -/
theorem Tm.rename_openBox
    {parent parent' : Scope source} (letter : Lock source target)
    (parentMap : TermRename parent parent') (localMap : Fin terms → Fin terms')
    (type : Ty Interval Guard (parent.freshChild letter) level) (operand : Tm Interval Guard parent)
    (shapes : ShapeSize target) :
    (Tm.openBox (shapes := shapes) letter type operand).rename (.locked parentMap localMap) =
      .openBox letter (type.rename (parentMap.freshChild letter)) (operand.rename parentMap) := rfl

variable (Interval Guard)

/-- Specified maps are input to insertion; their action expands by substitution. -/
structure Coercion {mode : Mode} (scope : Scope mode) (sourceLevel targetLevel : Nat) where
  domain : Ty Interval Guard scope sourceLevel
  codomain : Ty Interval Guard scope targetLevel
  body : Tm Interval Guard scope.bind

/-- Flat blocks have an implicit true guard. Directed guards are scoped by arity. -/
inductive BlockGuard : ShapeSize mode → Type where
  | flat : BlockGuard .flat
  | directed : Guard arity → BlockGuard (.directed arity)

/-- Declaration types live over exactly the preceding entries of the active block. -/
inductive Telescope {mode : Mode} (base : Scope mode) : Nat → Type where
  | nil : Telescope base 0
  | snoc : Telescope base terms → Ty Interval Guard (base.withTerms terms) level →
      Telescope base (terms + 1)

/-- A stack installs one shape guard and one finite telescope in each block. -/
inductive Context : {mode : Mode} → Scope mode → Type where
  | root : BlockGuard Guard shapes →
      Telescope Interval Guard (.root shapes 0) terms → Context (.root shapes terms)
  | locked (letter : Lock source target) : Context parent → BlockGuard Guard shapes →
      Telescope Interval Guard (.locked parent letter shapes 0) terms →
      Context (.locked parent letter shapes terms)

/-- A declaration carries its level and its type in the indexed scope. -/
structure Declaration {mode : Mode} (scope : Scope mode) where
  level : Nat
  type : Ty Interval Guard scope level

variable {Interval Guard}

/-- Find the declaration in the prefix in which its type was written. -/
def Telescope.lookupPrefix {base : Scope mode} :
    Telescope Interval Guard base terms → (index : Fin terms) →
      Declaration Interval Guard (base.withTerms index.val)
  | .nil, index => Fin.elim0 index
  | .snoc earlierEntries type, index =>
      withLast (motive := fun i => Declaration Interval Guard (base.withTerms i))
        ⟨_, type⟩ (fun earlier => earlierEntries.lookupPrefix earlier) index

@[simp] theorem Telescope.lookupPrefix_snoc_last {base : Scope mode}
    (tel : Telescope Interval Guard base terms)
    (type : Ty Interval Guard (base.withTerms terms) level) :
    (tel.snoc type).lookupPrefix (Fin.last terms) = ⟨level, type⟩ := by
  rw [lookupPrefix, withLast, dite_eq_right (show ¬ (Fin.last terms).val < terms from Nat.lt_irrefl terms)]

@[simp] theorem Telescope.lookupPrefix_snoc_castSucc {base : Scope mode}
    (tel : Telescope Interval Guard base terms)
    (type : Ty Interval Guard (base.withTerms terms) level) (index : Fin terms) :
    (tel.snoc type).lookupPrefix index.castSucc = tel.lookupPrefix index := by
  rw [lookupPrefix, withLast, dite_eq_left (show index.castSucc.val < terms from index.isLt)]
  rfl

/-- The declaration at an active position, read in its own prefix. -/
def Context.lookupPrefix {scope : Scope mode} (ctx : Context Interval Guard scope)
    (index : Fin scope.terms) : Declaration Interval Guard (scope.withTerms index.val) := by
  cases ctx with
  | root _ telescope => exact telescope.lookupPrefix index
  | locked _ _ _ telescope => exact telescope.lookupPrefix index

/-- Return the declared type weakened within the active block. -/
def Context.lookup {scope : Scope mode} (ctx : Context Interval Guard scope)
    (index : Fin scope.terms) : Declaration Interval Guard scope :=
  let declaration := ctx.lookupPrefix index
  ⟨declaration.level, declaration.type.rename (TermRename.prefixInclusion scope index.val
    (Nat.le_of_lt index.isLt))⟩

/-- Ordinary variable lookup by a local numerical position. -/
def Context.lookup? {scope : Scope mode} (ctx : Context Interval Guard scope)
    (index : Nat) : Option (Declaration Interval Guard scope) :=
  if h : index < scope.terms then some (ctx.lookup ⟨index, h⟩) else none

theorem Context.lookup?_isSome_iff {scope : Scope mode} (ctx : Context Interval Guard scope)
    (index : Nat) : (ctx.lookup? index).isSome = true ↔ index < scope.terms := by
  unfold lookup?
  by_cases h : index < scope.terms
  · rw [dite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [dite_eq_right h]
    exact ⟨fun impossible => Bool.noConfusion impossible, fun excessive => False.elim (h excessive)⟩

theorem Context.lookup?_eq_none_iff {scope : Scope mode} (ctx : Context Interval Guard scope)
    (index : Nat) : ctx.lookup? index = none ↔ scope.terms ≤ index := by
  unfold lookup?
  by_cases h : index < scope.terms
  · rw [dite_eq_left h]
    exact ⟨(fun impossible => nomatch impossible),
      fun bound => False.elim (Nat.not_lt_of_ge bound h)⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Nat.le_of_not_lt h, fun _ => rfl⟩

/-- Changing only the parent context data cannot change active lookup. -/
theorem Context.lookup?_locked_parent_irrelevant
    {parent : Scope source} (letter : Lock source target)
    (left right : Context Interval Guard parent) (guard : BlockGuard Guard shapes)
    (tel : Telescope Interval Guard (.locked parent letter shapes 0) terms) (index : Nat) :
    (Context.locked letter left guard tel).lookup? index =
      (Context.locked letter right guard tel).lookup? index := rfl

/-- Appending an empty block makes every direct lookup fail, even from a nonempty parent. -/
theorem Context.lookup?_empty_child {parent : Scope source} (letter : Lock source target)
    (ctx : Context Interval Guard parent) (guard : BlockGuard Guard (ShapeSize.empty target))
    (index : Nat) :
    (Context.locked letter ctx guard .nil).lookup? index = none :=
  (Context.lookup?_eq_none_iff _ _).2 (Nat.zero_le index)

end

end RzkCore.C1
