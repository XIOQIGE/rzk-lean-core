import RzkCore.C1.Judgment

/-!
# Typed C1 substitution at a lock

The modal fragment uses the existing C1 `Context`, syntax and `Environment`.
It includes unit, the directed signature, universes, level-zero quotation and
elimination, and modal formation, boxing and opening. Its open judgments use
the premise convention of specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, structural §§3–4.

The recursive definitions allow premises at parent scopes and fresh children.
The one-letter case consists of instantiating the parents with root blocks.
The other rules and conversion of the directed root calculus are separate.
-/

namespace RzkCore.C1.LockedMap

abbrev Ctx {mode : Mode} := @Context IntervalExpr Tope mode
abbrev TypeAt {mode : Mode} := @Ty IntervalExpr Tope mode
abbrev Term {mode : Mode} := @Tm IntervalExpr Tope mode
abbrev Map {mode : Mode} := @Substitution Tope mode

/-- The fresh active block has the true guard in either mode. -/
def freshGuard : (mode : Mode) → BlockGuard Tope (ShapeSize.empty mode)
  | .flat => .flat
  | .directed => .directed .top

def freshContext {p : Scope source} (Γ : Ctx p) (letter : Lock source target) : Ctx (p.freshChild letter) :=
  .locked letter Γ (freshGuard target) .nil

/-- Only the active guards constrain the active shape entries. -/
def Guarded {a b : ShapeSize mode} (left : BlockGuard Tope a) (right : BlockGuard Tope b)
    (shapes : BlockShapeMap a b) : Prop :=
  match left, right with
  | .flat, .flat => True
  | .directed φ, .directed ψ => ψ.Entails (φ.subst shapes)

/-- Local weakening from a fresh block to the current shape and term suffix. -/
def openResult {p : Scope source} {letter : Lock source target}
    (A : TypeAt (p.freshChild letter) level) (shapes : ShapeSize target) (n : Nat) :
    TypeAt (.locked p letter shapes n) level :=
  A.subst (Substitution.freshInclusion p letter shapes n)

mutual

/-- Open formation in the modal fragment. Ambient validity is checked separately. -/
inductive Form : {mode : Mode} → {p : Scope mode} → {level : Nat} → Ctx p → TypeAt p level → Prop
  | unit : Form Γ .unit
  | marked {p : Scope .directed} {Γ : Ctx p} : Form Γ .marked
  | family {p : Scope .directed} {Γ : Ctx p} {t : Term p} : HasType Γ t .marked → Form Γ (.family t)
  | universe : Form Γ (.universe u)
  | el : HasType Γ code (.universe 0) → Form Γ (.el 0 code)
  | modal {p : Scope source} {Γ : Ctx p} {letter : Lock source target}
      {A : TypeAt (p.freshChild letter) level} :
      Form (freshContext Γ letter) A → Form Γ (.modal letter A)

/-- Typing uses active lookup and records every type annotation on box and open. -/
inductive HasType : {mode : Mode} → {p : Scope mode} → {level : Nat} →
    Ctx p → Term p → TypeAt p level → Prop
  | var {p : Scope mode} {Γ : Ctx p} (i : Fin p.terms) :
      Form Γ (Γ.lookup i).type → HasType Γ (.var i) (Γ.lookup i).type
  | star : HasType Γ .star .unit
  | line {p : Scope .directed} {Γ : Ctx p} {r : IntervalExpr p.coords} : HasType Γ (.line r) .marked
  | quote {A : TypeAt p 0} : Form Γ A → HasType Γ (.quote A) (.universe 0)
  | box {p : Scope source} {Γ : Ctx p} {letter : Lock source target}
      {A : TypeAt (p.freshChild letter) level} {body : Term (p.freshChild letter)} :
      Form (freshContext Γ letter) A → HasType (freshContext Γ letter) body A →
      HasType Γ (.box letter A body) (.modal letter A)
  | openBox {p : Scope source} {letter : Lock source target} {Γ : Ctx p}
      {shapes : ShapeSize target} {guard : BlockGuard Tope shapes} {n : Nat}
      {tel : Telescope IntervalExpr Tope (.locked p letter shapes 0) n}
      {A : TypeAt (p.freshChild letter) level} {operand : Term p} :
      Form (freshContext Γ letter) A → HasType Γ operand (.modal letter A) →
      Form (.locked letter Γ guard tel) (openResult A shapes n) →
      HasType (.locked letter Γ guard tel) (.openBox letter A operand) (openResult A shapes n)

end

/-- These checks use the declaration as written in the preceding term prefix. -/
def TelescopeValid {base : Scope mode}
    (context : ∀ {n}, Telescope IntervalExpr Tope base n → Ctx (base.withTerms n)) :
    {n : Nat} → Telescope IntervalExpr Tope base n → Prop
  | _, .nil => True
  | _, .snoc earlier A => TelescopeValid context earlier ∧ Form (context earlier) A

/-- A locked context needs both a valid parent and a valid active telescope. -/
def Valid : {mode : Mode} → {p : Scope mode} → Ctx p → Prop
  | _, _, .root guard tel => TelescopeValid (.root guard) tel
  | _, _, .locked letter Γ guard tel => Valid Γ ∧ TelescopeValid (.locked letter Γ guard) tel

/-- Keep the entries strictly earlier than the selected declaration. -/
def declarationPrefix {base : Scope mode} : {n : Nat} →
    Telescope IntervalExpr Tope base n → (i : Fin n) → Telescope IntervalExpr Tope base i.val
  | _, .nil, i => i.elim0
  | _, .snoc earlier _, i =>
    Fin.lastCases (motive := fun j => Telescope IntervalExpr Tope base j.val)
      earlier (fun j => declarationPrefix earlier j) i

theorem TelescopeValid.declaration {base : Scope mode}
    {ctx : ∀ {n}, Telescope IntervalExpr Tope base n → Ctx (base.withTerms n)}
    {tel : Telescope IntervalExpr Tope base n} (h : TelescopeValid ctx tel) (i : Fin n) :
    TelescopeValid ctx (declarationPrefix tel i) ∧
      Form (ctx (declarationPrefix tel i)) (tel.lookupPrefix i).type := by
  induction tel with
  | nil => exact i.elim0
  | snoc earlier A ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [declarationPrefix, Fin.lastCases_last]
      change (fun d : Declaration IntervalExpr Tope _ =>
        TelescopeValid ctx earlier ∧ Form (ctx earlier) d.type) _
      rw [Telescope.lookupPrefix_snoc_last]
      exact h
    · simp only [declarationPrefix, Fin.lastCases_castSucc]
      change (fun d : Declaration IntervalExpr Tope _ =>
        TelescopeValid ctx (declarationPrefix earlier j) ∧ Form (ctx (declarationPrefix earlier j)) d.type) _
      rw [Telescope.lookupPrefix_snoc_castSucc]
      exact ih h.1 j

/-- The child prefix is itself valid and forms the declaration at its original level. -/
theorem Valid.childDeclaration {p : Scope source} {letter : Lock source target} {Γ : Ctx p}
    {a : ShapeSize target} {guard : BlockGuard Tope a}
    {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
    (h : Valid (.locked letter Γ guard tel)) (i : Fin n) :
    Valid (.locked letter Γ guard (declarationPrefix tel i)) ∧
      Form (.locked letter Γ guard (declarationPrefix tel i)) (tel.lookupPrefix i).type :=
  let checked := TelescopeValid.declaration (ctx := .locked letter Γ guard) h.2 i
  ⟨⟨h.1, checked.1⟩, checked.2⟩

/-- Typing of the active entries, in the destination block through its end. -/
def Images {p q : Scope mode} (Γ : Ctx p) (Δ : Ctx q) (s : Map p q) : Prop :=
  ∀ i, HasType Δ (s.variables i) ((Γ.lookup i).type.subst s)

/-- The common block structure of typed substitutions and lookup-preserving renamings. -/
inductive BlockMap (Entry : {mode : Mode} → {p q : Scope mode} →
    Ctx p → Ctx q → Map p q → Fin p.terms → Prop) :
    {mode : Mode} → {p q : Scope mode} → Ctx p → Ctx q → Map p q → Prop
  | root {guard : BlockGuard Tope a} {guard' : BlockGuard Tope b} :
      Guarded guard guard' shapes →
      (∀ i, Entry (.root guard tel) (.root guard' tel') (.root shapes terms) i) →
      BlockMap Entry (.root guard tel) (.root guard' tel') (.root shapes terms)
  | locked {p q : Scope source} {letter : Lock source target} {Γ : Ctx p} {Δ : Ctx q}
      {a b : ShapeSize target} {guard : BlockGuard Tope a} {guard' : BlockGuard Tope b}
      {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
      {tel' : Telescope IntervalExpr Tope (.locked q letter b 0) m}
      {parent : Map p q} {shapes : BlockShapeMap a b} {terms : Fin n → Term (.locked q letter b m)} :
      BlockMap Entry Γ Δ parent → Guarded guard guard' shapes →
      (∀ i, Entry (.locked letter Γ guard tel) (.locked letter Δ guard' tel')
        (.locked parent shapes terms) i) →
      BlockMap Entry (.locked letter Γ guard tel) (.locked letter Δ guard' tel')
        (.locked parent shapes terms)

/-- A typed open environment preserves every letter and has a separate parent proof. -/
abbrev OpenMap {p q : Scope mode} (Γ : Ctx p) (Δ : Ctx q) (s : Map p q) :=
  BlockMap (fun Γ Δ s i => HasType Δ (s.variables i) ((Γ.lookup i).type.subst s)) Γ Δ s

private def RenamedEntry (Γ : Ctx p) (Δ : Ctx q) (s : Map p q) (i : Fin p.terms) : Prop :=
  ∃ j, s.variables i = .var j ∧
    (⟨(Γ.lookup i).level, (Γ.lookup i).type.subst s⟩ : Declaration IntervalExpr Tope q) = Δ.lookup j

/-- The renaming test uses literal lookup and a variable image for each entry. -/
abbrev OpenRenaming {p q : Scope mode} (Γ : Ctx p) (Δ : Ctx q) (s : Map p q) :=
  BlockMap RenamedEntry Γ Δ s

/-- Public typing checks that the ambient context is valid. -/
structure CheckedTyping (Γ : Ctx p) (t : Term p) (A : TypeAt p level) : Prop where
  valid : Valid Γ
  derives : HasType Γ t A

/-- A typed environment acts on syntax in Γ to give syntax in Δ. -/
structure TypedMap (Γ : Ctx p) (Δ : Ctx q) (s : Map p q) : Prop where
  codomainValid : Valid Γ
  domainValid : Valid Δ
  openMap : OpenMap Γ Δ s

theorem HasType.formation (h : HasType Γ t A) : Form Γ A := by
  cases h with
  | var _ h => exact h
  | star => exact .unit
  | line => exact .marked
  | quote => exact .universe
  | box h _ => exact .modal h
  | openBox _ _ h => exact h

theorem Valid.freshChild {p : Scope source} {Γ : Ctx p} (h : Valid Γ) (letter : Lock source target) :
    Valid (freshContext Γ letter) := ⟨h, True.intro⟩

theorem BlockMap.entries {p q : Scope mode} {Γ : Ctx p} {Δ : Ctx q} {s : Map p q}
    (h : BlockMap Entry Γ Δ s) : ∀ i, Entry Γ Δ s i := by
  cases h with
  | root _ entries => exact entries
  | locked _ _ entries => exact entries

theorem OpenMap.images (h : OpenMap Γ Δ s) : Images Γ Δ s :=
  h.entries

/-- The image type uses only earlier active entries and the matching parent map. -/
theorem OpenMap.imagePrefix {p q : Scope mode} {Γ : Ctx p} {Δ : Ctx q} {s : Map p q}
    (h : OpenMap Γ Δ s) (i : Fin p.terms) :
    HasType Δ (s.variables i)
      ((Γ.lookupPrefix i).type.subst
        (s.comp (Substitution.prefixInclusion p i.val (Nat.le_of_lt i.isLt)))) := by
  rw [Ty.subst_comp]
  change (fun d : Declaration IntervalExpr Tope p => HasType Δ (s.variables i) (d.type.subst s))
    ⟨_, (Γ.lookupPrefix i).type.subst (Substitution.prefixInclusion p i.val _)⟩
  rw [← Context.lookup_subst_prefix]
  exact h.images i

theorem BlockMap.freshChild {p q : Scope source} {Γ : Ctx p} {Δ : Ctx q} {s : Map p q}
    (h : BlockMap Entry Γ Δ s) (letter : Lock source target) :
    BlockMap Entry (freshContext Γ letter) (freshContext Δ letter) (s.freshChild letter) := by
  refine .locked h ?_ (fun i => i.elim0)
  cases target with
  | flat => trivial
  | directed => intro _ _ _; rfl

theorem BlockMap.parent {p q : Scope source} {letter : Lock source target}
    {Γ : Ctx p} {Δ : Ctx q} {a b : ShapeSize target}
    {guard : BlockGuard Tope a} {guard' : BlockGuard Tope b}
    {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
    {tel' : Telescope IntervalExpr Tope (.locked q letter b 0) m}
    {s : Map (.locked p letter a n) (.locked q letter b m)}
    (h : BlockMap Entry (.locked letter Γ guard tel) (.locked letter Δ guard' tel') s) :
    BlockMap Entry Γ Δ s.parent := by
  cases h with
  | locked hp _ _ => exact hp

theorem TypedMap.freshChild {p q : Scope source} {Γ : Ctx p} {Δ : Ctx q} {s : Map p q}
    (h : TypedMap Γ Δ s) (letter : Lock source target) :
    TypedMap (freshContext Γ letter) (freshContext Δ letter) (s.freshChild letter) :=
  ⟨h.codomainValid.freshChild letter, h.domainValid.freshChild letter, h.openMap.freshChild letter⟩

theorem TypedMap.parent {p q : Scope source} {letter : Lock source target}
    {Γ : Ctx p} {Δ : Ctx q} {a b : ShapeSize target}
    {guard : BlockGuard Tope a} {guard' : BlockGuard Tope b}
    {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
    {tel' : Telescope IntervalExpr Tope (.locked q letter b 0) m}
    {s : Map (.locked p letter a n) (.locked q letter b m)}
    (h : TypedMap (.locked letter Γ guard tel) (.locked letter Δ guard' tel') s) :
    TypedMap Γ Δ s.parent :=
  ⟨h.codomainValid.1, h.domainValid.1, h.openMap.parent⟩

/-- Opening's result type commutes with local weakening and truncation. -/
theorem openResult_subst {p q : Scope source} {letter : Lock source target}
    {a b : ShapeSize target} {n m : Nat} (A : TypeAt (p.freshChild letter) level)
    (s : Map (.locked p letter a n) (.locked q letter b m)) :
    (openResult A a n).subst s = openResult (A.subst (s.parent.freshChild letter)) b m := by
  simp only [openResult, ← Ty.subst_comp, Substitution.freshInclusion_square]

private abbrev EntryTest := {mode : Mode} → {p q : Scope mode} →
    Ctx p → Ctx q → Map p q → Fin p.terms → Prop

private def FormTransport (Entry : EntryTest) {p : Scope mode} (Γ : Ctx p) (A : TypeAt p level) : Prop :=
  ∀ {q : Scope mode} {Δ : Ctx q} {s : Map p q}, BlockMap Entry Γ Δ s → Form Δ (A.subst s)

private def TypingTransport (Entry : EntryTest) {p : Scope mode} (Γ : Ctx p) (t : Term p) (A : TypeAt p level) : Prop :=
  ∀ {q : Scope mode} {Δ : Ctx q} {s : Map p q},
    BlockMap Entry Γ Δ s → HasType Δ (t.subst s) (A.subst s)

private theorem transportOpenBox {Entry : EntryTest} {p : Scope source} {letter : Lock source target} {Γ : Ctx p}
    {shapes : ShapeSize target} {guard : BlockGuard Tope shapes} {n : Nat}
    {tel : Telescope IntervalExpr Tope (.locked p letter shapes 0) n}
    {A : TypeAt (p.freshChild letter) level} {operand : Term p}
    (annotation : FormTransport Entry (freshContext Γ letter) A)
    (argument : TypingTransport Entry Γ operand (.modal letter A))
    (result : FormTransport Entry (.locked letter Γ guard tel) (openResult A shapes n)) :
    TypingTransport Entry (.locked letter Γ guard tel) (.openBox letter A operand) (openResult A shapes n) := by
  intro q Δ s hs
  cases hs with
  | locked hp hg hi =>
    rw [Tm.subst_openBox, openResult_subst]
    have hResult := result (.locked hp hg hi)
    rw [openResult_subst] at hResult
    exact .openBox (annotation (hp.freshChild letter)) (argument hp) hResult

private theorem transport (Entry : EntryTest)
    (lookupStep : ∀ {mode : Mode} {p q : Scope mode} {Γ : Ctx p} {Δ : Ctx q} {s : Map p q} (i),
      Entry Γ Δ s i → Form Δ ((Γ.lookup i).type.subst s) →
      HasType Δ (s.variables i) ((Γ.lookup i).type.subst s)) :
    (∀ {mode : Mode} {p : Scope mode} {level Γ A}, @Form mode p level Γ A → FormTransport Entry Γ A) ∧
    (∀ {mode : Mode} {p : Scope mode} {level Γ t A}, @HasType mode p level Γ t A → TypingTransport Entry Γ t A) := by
  let unitCase : ∀ {mode : Mode} {p : Scope mode} {Γ : Ctx p}, FormTransport Entry Γ .unit :=
    by intro _ _ _ _ _ _ _; exact .unit
  let markedCase : ∀ {p : Scope .directed} {Γ : Ctx p}, FormTransport Entry Γ .marked :=
    by intro _ _ _ _ _ _; exact .marked
  let familyCase : ∀ {p : Scope .directed} {Γ : Ctx p} {t : Term p},
      HasType Γ t .marked → TypingTransport Entry Γ t .marked → FormTransport Entry Γ (.family t) :=
    fun _ ht => by intro _ _ _ hs; exact .family (ht hs)
  let universeCase : ∀ {mode : Mode} {p : Scope mode} {Γ : Ctx p} {u},
      FormTransport Entry Γ (.universe u) := by intro _ _ _ _ _ _ _ _; exact .universe
  let elCase : ∀ {mode : Mode} {p : Scope mode} {Γ : Ctx p} {t : Term p},
      HasType Γ t (.universe 0) → TypingTransport Entry Γ t (.universe 0) → FormTransport Entry Γ (.el 0 t) :=
    fun _ ht => by intro _ _ _ hs; exact .el (ht hs)
  let modalCase : ∀ {source target : Mode} {p : Scope source} {Γ : Ctx p}
      {letter : Lock source target} {level} {A : TypeAt (p.freshChild letter) level},
      Form (freshContext Γ letter) A → FormTransport Entry (freshContext Γ letter) A →
        FormTransport Entry Γ (.modal letter A) := fun _ hA => by intro _ _ _ hs; exact .modal (hA (hs.freshChild _))
  let varCase : ∀ {mode : Mode} {p : Scope mode} {Γ : Ctx p} (i : Fin p.terms),
      Form Γ (Γ.lookup i).type → FormTransport Entry Γ (Γ.lookup i).type →
        TypingTransport Entry Γ (.var i) (Γ.lookup i).type := fun i _ hA => by
      intro _ _ _ hs
      exact lookupStep i (hs.entries i) (hA hs)
  let starCase : ∀ {mode : Mode} {p : Scope mode} {Γ : Ctx p}, TypingTransport Entry Γ .star .unit :=
    by intro _ _ _ _ _ _ _; exact .star
  let lineCase : ∀ {p : Scope .directed} {Γ : Ctx p} {r : IntervalExpr p.coords},
      TypingTransport Entry Γ (.line r) .marked := by intro _ _ _ _ _ _ _; exact .line
  let quoteCase : ∀ {mode : Mode} {p : Scope mode} {Γ : Ctx p} {A : TypeAt p 0},
      Form Γ A → FormTransport Entry Γ A → TypingTransport Entry Γ (.quote A) (.universe 0) :=
    fun _ hA => by intro _ _ _ hs; exact .quote (hA hs)
  let boxCase : ∀ {source target : Mode} {p : Scope source} {Γ : Ctx p}
      {letter : Lock source target} {level} {A : TypeAt (p.freshChild letter) level} {body},
      Form (freshContext Γ letter) A → HasType (freshContext Γ letter) body A →
      FormTransport Entry (freshContext Γ letter) A → TypingTransport Entry (freshContext Γ letter) body A →
      TypingTransport Entry Γ (.box letter A body) (.modal letter A) :=
    fun _ _ hA hBody => by intro _ _ _ hs; exact .box (hA (hs.freshChild _)) (hBody (hs.freshChild _))
  refine ⟨?_, ?_⟩ <;> intro mode p level Γ
  · intro A h
    exact Form.rec (motive_1 := fun Γ A _ => FormTransport Entry Γ A)
      (motive_2 := fun Γ t A _ => TypingTransport Entry Γ t A)
      unitCase markedCase familyCase universeCase elCase modalCase varCase starCase lineCase
      quoteCase boxCase (fun _ _ _ => transportOpenBox) h
  · intro t A h
    exact HasType.rec (motive_1 := fun Γ A _ => FormTransport Entry Γ A)
      (motive_2 := fun Γ t A _ => TypingTransport Entry Γ t A)
      unitCase markedCase familyCase universeCase elCase modalCase varCase starCase lineCase
      quoteCase boxCase (fun _ _ _ => transportOpenBox) h

theorem Form.subst (h : Form Γ A) (hs : OpenMap Γ Δ s) : Form Δ (A.subst s) :=
  (transport _ (fun _ hi _ => hi)).1 h hs

theorem HasType.subst (h : HasType Γ t A) (hs : OpenMap Γ Δ s) :
    HasType Δ (t.subst s) (A.subst s) :=
  (transport _ (fun _ hi _ => hi)).2 h hs

private theorem renamedVariable {p q : Scope mode} {Γ : Ctx p} {Δ : Ctx q} {s : Map p q}
    (i : Fin p.terms) (hi : RenamedEntry Γ Δ s i) :
    Form Δ ((Γ.lookup i).type.subst s) → HasType Δ (s.variables i) ((Γ.lookup i).type.subst s) := by
  obtain ⟨j, hterm, hlookup⟩ := hi
  rw [hterm]
  change (fun d : Declaration IntervalExpr Tope q => Form Δ d.type → HasType Δ (.var j) d.type)
    ⟨_, (Γ.lookup i).type.subst s⟩
  rw [hlookup]
  exact HasType.var j

/-- Lookup-preserving renamings transport open judgments before any validity check. -/
theorem Form.rename (h : Form Γ A) (hs : OpenRenaming Γ Δ s) : Form Δ (A.subst s) :=
  (transport RenamedEntry renamedVariable).1 h hs

theorem HasType.rename (h : HasType Γ t A) (hs : OpenRenaming Γ Δ s) :
    HasType Δ (t.subst s) (A.subst s) :=
  (transport RenamedEntry renamedVariable).2 h hs

private theorem guardedIdentity (guard : BlockGuard Tope a) :
    Guarded guard guard (BlockShapeMap.identity a) := by
  cases guard with
  | flat => trivial
  | directed φ =>
    change φ.Entails (φ.subst (ShapeTuple.id _))
    rw [Tope.subst_id]
    exact fun _ _ h => h

private theorem renamedIdentity {p : Scope mode} (Γ : Ctx p) (i : Fin p.terms) :
    RenamedEntry Γ Γ (Substitution.identity p) i := by
  refine ⟨i, Substitution.variables_identity p i, ?_⟩
  exact congrArg (fun A => (⟨(Γ.lookup i).level, A⟩ : Declaration IntervalExpr Tope p))
    ((Γ.lookup i).type.subst_id)

theorem OpenRenaming.identity {p : Scope mode} (Γ : Ctx p) :
    OpenRenaming Γ Γ (Substitution.identity p) := by
  induction Γ with
  | root guard tel => exact .root (guardedIdentity guard) (renamedIdentity (.root guard tel))
  | locked letter Γ guard tel ih =>
    exact .locked ih (guardedIdentity guard) (renamedIdentity (.locked letter Γ guard tel))

/-- Fresh-child projection is a renaming, with no images to check in the child. -/
theorem OpenRenaming.freshInclusion {p : Scope source} {letter : Lock source target} (Γ : Ctx p)
    {a : ShapeSize target} (guard : BlockGuard Tope a)
    (tel : Telescope IntervalExpr Tope (.locked p letter a 0) n) :
    OpenRenaming (freshContext Γ letter) (.locked letter Γ guard tel)
      (Substitution.freshInclusion p letter a n) := by
  refine .locked (OpenRenaming.identity Γ) ?_ (fun i => i.elim0)
  cases guard with
  | flat => trivial
  | directed => intro _ _ _; rfl

theorem Form.weakenFresh {p : Scope source} {letter : Lock source target} {Γ : Ctx p}
    {a : ShapeSize target} {guard : BlockGuard Tope a}
    {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
    {A : TypeAt (p.freshChild letter) level} (h : Form (freshContext Γ letter) A) :
    Form (.locked letter Γ guard tel) (openResult A a n) :=
  h.rename (OpenRenaming.freshInclusion Γ guard tel)

/-- A valid local suffix can open a parent operand using the weakened annotation. -/
theorem CheckedTyping.openBox {p : Scope source} {letter : Lock source target} {Γ : Ctx p}
    {a : ShapeSize target} {guard : BlockGuard Tope a}
    {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
    {A : TypeAt (p.freshChild letter) level} {operand : Term p}
    (hValid : Valid (.locked letter Γ guard tel))
    (hA : Form (freshContext Γ letter) A) (ht : HasType Γ operand (.modal letter A)) :
    CheckedTyping (.locked letter Γ guard tel) (.openBox letter A operand) (openResult A a n) :=
  ⟨hValid, .openBox hA ht hA.weakenFresh⟩

theorem CheckedTyping.subst (h : CheckedTyping Γ t A) (hs : TypedMap Γ Δ s) :
    CheckedTyping Δ (t.subst s) (A.subst s) :=
  ⟨hs.domainValid, h.derives.subst hs.openMap⟩

/-- The operand is reindexed by the parent map and the annotation by its fresh lift. -/
theorem CheckedTyping.subst_openBox {p q : Scope source} {letter : Lock source target}
    {Γ : Ctx p} {Δ : Ctx q} {a b : ShapeSize target}
    {guard : BlockGuard Tope a} {guard' : BlockGuard Tope b}
    {tel : Telescope IntervalExpr Tope (.locked p letter a 0) n}
    {tel' : Telescope IntervalExpr Tope (.locked q letter b 0) m}
    {s : Map (.locked p letter a n) (.locked q letter b m)}
    {A : TypeAt (p.freshChild letter) level} {operand : Term p}
    (h : CheckedTyping (.locked letter Γ guard tel) (.openBox letter A operand) (openResult A a n))
    (hs : TypedMap (.locked letter Γ guard tel) (.locked letter Δ guard' tel') s) :
    CheckedTyping (.locked letter Δ guard' tel')
      (.openBox letter (A.subst (s.parent.freshChild letter)) (operand.subst s.parent))
      (openResult (A.subst (s.parent.freshChild letter)) b m) := by
  cases s with
  | locked _ _ _ => simpa only [Tm.subst_openBox, openResult_subst, Environment.parent] using h.subst hs

section DirectedRoot

mutual

/-- The type constructors shared with the directed-root judgments in this module. -/
def SharedType : {mode : Mode} → {p : Scope mode} → {level : Nat} → TypeAt p level → Prop
  | _, _, _, .unit | _, _, _, .marked | _, _, _, .universe _ => True
  | _, _, _, .family t | _, _, _, .el 0 t => SharedTerm t
  | _, _, _, _ => False

/-- The term constructors shared with the directed-root judgments in this module. -/
def SharedTerm : {mode : Mode} → {p : Scope mode} → Term p → Prop
  | _, _, .var _ | _, _, .star | _, _, .line _ => True
  | _, _, .quote A => SharedType A
  | _, _, _ => False

end

private def ToRootForm : {mode : Mode} → {p : Scope mode} → {level : Nat} →
    Ctx p → TypeAt p level → Prop
  | _, _, _, .locked .., _ => True
  | .directed, _, _, .root (.directed guard) tel, A => SharedType A → Judgment.Form ⟨guard, tel⟩ A
  | _, _, _, _, _ => True

private def ToRootTyping : {mode : Mode} → {p : Scope mode} → {level : Nat} →
    Ctx p → Term p → TypeAt p level → Prop
  | _, _, _, .locked .., _, _ => True
  | .directed, _, _, .root (.directed guard) tel, t, A =>
    SharedTerm t → SharedType A → Judgment.HasType ⟨guard, tel⟩ t A
  | _, _, _, _, _, _ => True

private theorem rootUnit (Γ : Ctx p) : ToRootForm Γ .unit := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro _; exact .unit)

private theorem rootMarked {p : Scope .directed} (Γ : Ctx p) : ToRootForm Γ .marked := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard; intro _; exact .marked

private theorem rootFamily {p : Scope .directed} {Γ : Ctx p} {t : Term p}
    (ht : ToRootTyping Γ t .marked) : ToRootForm Γ (.family t) := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard; intro shared; exact .family (ht shared True.intro)

private theorem rootUniverse (Γ : Ctx p) : ToRootForm Γ (.universe u) := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro _; exact .universe)

private theorem rootEl {Γ : Ctx p} {t : Term p} (ht : ToRootTyping Γ t (.universe 0)) :
    ToRootForm Γ (.el 0 t) := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro shared; exact .el (ht shared True.intro))

private theorem rootModal {p : Scope source} (Γ : Ctx p) {letter : Lock source target}
    (A : TypeAt (p.freshChild letter) level) : ToRootForm Γ (.modal letter A) := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | exact False.elim

private theorem rootVar {p : Scope mode} {Γ : Ctx p} (i : Fin p.terms)
    (hA : ToRootForm Γ (Γ.lookup i).type) : ToRootTyping Γ (.var i) (Γ.lookup i).type := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro _ shared; exact .var i (hA shared))

private theorem rootStar (Γ : Ctx p) : ToRootTyping Γ .star .unit := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro _ _; exact .star .unit)

private theorem rootLine {p : Scope .directed} (Γ : Ctx p) (r : IntervalExpr p.coords) :
    ToRootTyping Γ (.line r) .marked := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard; intro _ _; exact .line .marked

private theorem rootQuote {Γ : Ctx p} {A : TypeAt p 0} (hA : ToRootForm Γ A) :
    ToRootTyping Γ (.quote A) (.universe 0) := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro shared _; exact .quote (hA shared) .universe)

private theorem rootBox {p : Scope source} (Γ : Ctx p) {letter : Lock source target}
    (A : TypeAt (p.freshChild letter) level) (t : Term (p.freshChild letter)) :
    ToRootTyping Γ (.box letter A t) (.modal letter A) := by
  cases Γ with
  | locked => trivial
  | root guard _ => cases guard <;> first | trivial | (intro impossible; exact impossible.elim)

private theorem toRoot :
    (∀ {mode : Mode} {p : Scope mode} {level Γ A}, @Form mode p level Γ A → ToRootForm Γ A) ∧
    (∀ {mode : Mode} {p : Scope mode} {level Γ t A}, @HasType mode p level Γ t A → ToRootTyping Γ t A) := by
  refine ⟨?_, ?_⟩ <;> intro mode p level Γ
  · intro A h
    exact Form.rec (motive_1 := fun Γ A _ => ToRootForm Γ A)
      (motive_2 := fun Γ t A _ => ToRootTyping Γ t A)
      (rootUnit _) (rootMarked _) (fun _ => rootFamily) (rootUniverse _) (fun _ => rootEl)
      (fun _ _ => rootModal _ _) (fun i _ => rootVar i) (rootStar _) (rootLine _ _) (fun _ => rootQuote)
      (fun _ _ _ _ => rootBox _ _ _) (fun _ _ _ _ _ _ => True.intro) h
  · intro t A h
    exact HasType.rec (motive_1 := fun Γ A _ => ToRootForm Γ A)
      (motive_2 := fun Γ t A _ => ToRootTyping Γ t A)
      (rootUnit _) (rootMarked _) (fun _ => rootFamily) (rootUniverse _) (fun _ => rootEl)
      (fun _ _ => rootModal _ _) (fun i _ => rootVar i) (rootStar _) (rootLine _ _) (fun _ => rootQuote)
      (fun _ _ _ _ => rootBox _ _ _) (fun _ _ _ _ _ _ => True.intro) h

/-- The common modal-free constructors retain their typing in the #1666 root calculus. -/
theorem HasType.toDirectedRoot {Γ : Judgment.Block k n} {t : Judgment.Term k n}
    {A : Judgment.TypeAt k n level} (h : HasType Γ.toContext t A)
    (ht : SharedTerm t) (hA : SharedType A) : Judgment.HasType Γ t A :=
  toRoot.2 h ht hA

theorem Form.toDirectedRoot {Γ : Judgment.Block k n} {A : Judgment.TypeAt k n level}
    (h : Form Γ.toContext A) (hA : SharedType A) : Judgment.Form Γ A :=
  toRoot.1 h hA

/-- All declarations in the telescope use the common type constructors. -/
def SharedTelescope {base : Scope mode} : {n : Nat} → Telescope IntervalExpr Tope base n → Prop
  | _, .nil => True
  | _, .snoc earlier A => SharedTelescope earlier ∧ SharedType A

theorem Valid.toDirectedRoot {Γ : Judgment.Block k n} (h : Valid Γ.toContext)
    (hs : SharedTelescope Γ.telescope) : Judgment.Valid Γ := by
  cases Γ with
  | mk guard tel =>
    induction tel with
    | nil => exact .empty
    | snoc earlier A ih =>
      exact .snoc (ih h.1 hs.1) (Form.toDirectedRoot (Γ := ⟨guard, earlier⟩) h.2 hs.2)

/-- Reuse a directed-root environment in the existing root calculus on common inputs. -/
theorem TypedMap.toDirectedRoot {Γ : Judgment.Block k n} {Δ : Judgment.Block l m}
    {s : Judgment.RawMap k n l m} (h : TypedMap Γ.toContext Δ.toContext s)
    (hΓ : SharedTelescope Γ.telescope) (hΔ : SharedTelescope Δ.telescope)
    (hs : ∀ i, SharedTerm (s.variables i) ∧ SharedType ((Γ.lookup i).type.subst s)) :
    Judgment.TypedMap Γ Δ s := by
  have checked : ∀ i, Judgment.HasType Δ (s.variables i) ((Γ.lookup i).type.subst s) :=
    fun i => HasType.toDirectedRoot (h.openMap.images i) (hs i).1 (hs i).2
  have hg : Judgment.Guarded Γ Δ s := by
    cases Γ with
    | mk guard tel =>
      cases Δ with
      | mk guard' tel' =>
        cases h.openMap with
        | root hguard _ => exact hguard
  exact ⟨h.codomainValid.toDirectedRoot hΓ, h.domainValid.toDirectedRoot hΔ,
    ⟨hg, fun i => (checked i).formation, checked⟩⟩

end DirectedRoot

end RzkCore.C1.LockedMap
