import RzkCore.DependentPi
import RzkBridge.LocalInterpretation

/-!
# Simultaneous ordinary substitutions over a semantic telescope

A renaming preserves the actual types and sections stored at each
index. A general replacement denotes the pulled-back slot in every
further weakening. These conditions are local to the variables.

For the initial universe fragment, `Fits.sound` builds the map over the
unchanged horizontal base from syntax alone. Its images are variables
with the required shifted annotation, or universe expressions at strictly
higher levels. This does not cover all Core substitution images.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Substitution

universe u
noncomputable section
variable {μ : Cardinal.{u}} {B D E : BisimplicialSet.{u}}

private abbrev P := ordinalComprehension μ

abbrev Entry (μ : Cardinal.{u}) (B : BisimplicialSet.{u}) := InterpretedTerm (ordinalSplit μ) B

def pull (σ : D ⟶ B) (b : Entry μ B) : Entry μ D :=
  ⟨b.1.reindex σ, P.reindex σ b.2⟩

theorem pack {X Y : RealizedTable μ μ B} (e : X = Y)
    {a : Section (ordinalSplit μ) X} {b : Section (ordinalSplit μ) Y}
    (h : a.transport e = b) : (⟨X, a⟩ : Entry μ B) = ⟨Y, b⟩ := by
  cases e
  cases h
  rfl

theorem pull_id (a : Entry μ B) : pull (𝟙 B) a = a :=
  pack _ (P.reindex_id a.2)

theorem pull_comp (σ : D ⟶ B) (τ : E ⟶ D) (a : Entry μ B) :
    pull (τ ≫ σ) a = pull τ (pull σ a) :=
  pack _ (P.reindex_comp σ τ a.2)

variable {G F W : Tel μ}

abbrev push (G : Tel μ) (T : RealizedTable μ μ G.1) : Tel μ := ⟨T.display.total, G.2.extend T⟩

abbrev slot (G : Tel μ) (i : ℕ) := G.2.lookup P i

abbrev top (T : RealizedTable μ μ B) : Entry μ T.display.total :=
  ⟨T.reindex T.display.proj, P.generic T⟩

theorem slot_succ (T : RealizedTable μ μ G.1) (i : ℕ) :
    slot (push G T) (i+1) = (slot G i).map (pull T.display.proj) := rfl

theorem top_square (σ : D ⟶ B) (T : RealizedTable μ μ B) :
    pull (P.square σ T).map (top T) = top (T.reindex σ) :=
  pack _ (P.generic_square σ T)

theorem top_pair (σ : D ⟶ B) (T : RealizedTable μ μ B)
    (a : Section (ordinalSplit μ) (T.reindex σ)) :
    pull (P.pair σ T a).val (top T) = ⟨T.reindex σ, a⟩ :=
  pack _ (P.reindex_generic_pair σ T a)

theorem top_section {T : RealizedTable μ μ B} (a : Section (ordinalSplit μ) T) :
    pull a.val (top T) = ⟨T, a⟩ := by
  have h := top_pair (𝟙 B) T (P.reindex (𝟙 B) a)
  have e : (P.pair (𝟙 B) T (P.reindex (𝟙 B) a)).val = a.val :=
    (P.pair_reindex _ a).trans (Category.id_comp _)
  rw [e] at h
  exact h.trans (pull_id ⟨T, a⟩)

/-- No comparison of two unrelated types through an untyped value. -/
def Renames (G F : Tel μ) (ρ : TermRenaming) (σ : F.1 ⟶ G.1) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃b : Entry μ G.1⦄, slot G i = some b → slot F (ρ i) = some (pull σ b)

variable {σ : F.1 ⟶ G.1} {τ : W.1 ⟶ F.1} {ρ η : TermRenaming}

theorem Renames.refl (G : Tel μ) : Renames G G id (𝟙 G.1) := by
  intro i b e
  rw [pull_id]
  exact e

theorem Renames.comp (r : Renames G F ρ σ) (s : Renames F W η τ) :
    Renames G W (η ∘ ρ) (τ ≫ σ) := by
  intro i b e
  rw [pull_comp]
  exact s (r e)

theorem Renames.drop (G : Tel μ) (T : RealizedTable μ μ G.1) :
    Renames G (push G T) Nat.succ T.display.proj := by
  intro i b e
  rw [slot_succ, e, Option.map_some]

theorem Renames.lift (r : Renames G F ρ σ) (T : RealizedTable μ μ G.1) :
    Renames (push G T) (push F (T.reindex σ)) ρ.lift (P.square σ T).map := by
  intro i b e
  cases i with
  | zero =>
    have h : top T = b := Option.some.inj e
    rw [← h]
    exact congrArg some (top_square σ T).symm
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨c, hc, rfl⟩ := e
    erw [TermRenaming.lift, slot_succ, r hc, Option.map_some, ← pull_comp, ← pull_comp]
    exact congrArg (fun f => some (pull f c)) (P.square σ T).commutes.symm

variable {L : UniverseLimits} {I : PartialInterpretation (ordinary μ) L}
    {a : Expr} {b : Entry μ F.1} {t : TermSubst}

def reads (I : PartialInterpretation (ordinary μ) L) (ctx : Context)
    (F : Tel μ) (a : Expr) (b : Entry μ F.1) : Prop :=
  I.TermDenotes ctx F b.1 a b.2

theorem reads_var {i : ℕ} (ctx : Context) (e : slot F i = some b)
    (h : I.comprehension = P) : reads I ctx F (.var i) b := by
  change I.values.read F.2 i = some (I.values.encode b.2)
  have hl : F.2.lookup I.comprehension i = some b := by rw [h]; exact e
  exact (congrArg (Option.map (fun z : Entry μ F.1 => I.values.encode z.2)) hl)

/-- A replacement may itself be an open term. It must be read correctly
at every ready target reached by a telescope renaming. -/
def Stable (I : PartialInterpretation (ordinary μ) L) (F : Tel μ) (a : Expr)
    (b : Entry μ F.1) : Prop :=
  ∀ ⦃W : Tel μ⦄ ⦃η : TermRenaming⦄ ⦃τ : W.1 ⟶ F.1⦄,
    Renames F W η τ → ∀ ⦃ctx : Context⦄, I.ContextReady ctx W →
      reads I ctx W (a.renameTerm η) (pull τ b)

private theorem rename_id (a : Expr) : a.renameTerm id = a := by
  have h : TermRenaming.lift id = id := by funext i; cases i <;> rfl
  induction a <;> simp [Expr.renameTerm, *]

theorem Stable.here (s : Stable I F a b) {ctx : Context} (h : I.ContextReady ctx F) :
    reads I ctx F a b := by
  have e := s (Renames.refl F) h
  rw [rename_id, pull_id] at e
  exact e

theorem Stable.rename (s : Stable I F a b) (r : Renames F W η τ) :
    Stable I W (a.renameTerm η) (pull τ b) := by
  intro V ν υ q ctx h
  rw [Expr.renameTerm_comp, ← pull_comp]
  exact s (r.comp q) h

theorem stable_var (h : I.comprehension = P) {i : ℕ} (e : slot F i = some b) :
    Stable I F (.var i) b := by
  intro W η τ r ctx _
  exact reads_var ctx (r e) h

/-- A simultaneous substitution is tested against every original slot.
The target expression is the actual de Bruijn replacement at that index. -/
def Replaces (I : PartialInterpretation (ordinary μ) L) (G F : Tel μ) (t : TermSubst)
    (σ : F.1 ⟶ G.1) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃c : Entry μ G.1⦄, slot G i = some c → Stable I F (t i) (pull σ c)

theorem Renames.replaces (r : Renames G F ρ σ) (h : I.comprehension = P) :
    Replaces I G F (fun i => .var (ρ i)) σ := by
  intro i c e
  exact stable_var h (r e)

theorem Replaces.rename (r : Replaces I G F t σ) (s : Renames F W η τ) :
    Replaces I G W (fun i => (t i).renameTerm η) (τ ≫ σ) := by
  intro i c e
  rw [pull_comp]
  exact (r e).rename s

theorem Replaces.lift (r : Replaces I G F t σ) (h : I.comprehension = P)
    (T : RealizedTable μ μ G.1) :
    Replaces I (push G T) (push F (T.reindex σ)) t.lift (P.square σ T).map := by
  intro i c e
  cases i with
  | zero =>
    have hc : top T = c := Option.some.inj e
    rw [← hc]
    exact stable_var h (i := 0) (congrArg some (top_square σ T).symm)
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨d, hd, rfl⟩ := e
    have eq : pull (P.square σ T).map (pull T.display.proj d) =
        pull (T.reindex σ).display.proj (pull σ d) := by
      erw [← pull_comp, ← pull_comp]
      exact congrArg (fun f => pull f d) (P.square σ T).commutes
    erw [eq]
    exact (r hd).rename (Renames.drop F (T.reindex σ))

def cons (a : Expr) (t : TermSubst) : TermSubst
  | 0 => a
  | i + 1 => t i

theorem Replaces.cons (r : Replaces I G F t σ)
    (T : RealizedTable μ μ G.1) {v : Section (ordinalSplit μ) (T.reindex σ)}
    (s : Stable I F a ⟨T.reindex σ, v⟩) :
    Replaces I (push G T) F (Substitution.cons a t) (P.pair σ T v).val := by
  intro i c e
  cases i with
  | zero =>
    have hc : top T = c := Option.some.inj e
    erw [← hc, top_pair]
    exact s
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨d, hd, rfl⟩ := e
    have eq : pull (P.pair σ T v).val (pull T.display.proj d) = pull σ d := by
      erw [← pull_comp]
      exact congrArg (fun f => pull f d) (P.pair σ T v).property
    erw [eq]
    exact r hd

theorem Stable.single (s : Stable I F a b) (h : I.comprehension = P) :
    Replaces I (push F b.1) F (.single a) b.2.val := by
  intro i c e
  cases i with
  | zero =>
    have hc : top b.1 = c := Option.some.inj e
    erw [← hc, top_section]
    exact s
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨d, hd, rfl⟩ := e
    have eq : pull b.2.val (pull b.1.display.proj d) = d := by
      erw [← pull_comp]
      exact (congrArg (fun f => pull f d) b.2.property).trans (pull_id d)
    erw [eq]
    exact stable_var h hd

theorem Replaces.precompose (r : Replaces I G F t σ)
    {D : Tel μ} {f : G.1 ⟶ D.1} (s : Renames D G ρ f) :
    Replaces I D F (fun i => t (ρ i)) (σ ≫ f) := by
  intro i c e
  rw [pull_comp]
  exact r (s e)

variable {ctx : Context} {i : ℕ} {c : Entry μ G.1}

theorem Replaces.variable (r : Replaces I G F t σ)
    (e : slot G i = some c) (ok : I.ContextReady ctx F) (Ξ : CubeCtx) :
    reads I ctx F ((Expr.var i).substTerm Ξ t) (pull σ c) :=
  (r e).here ok

theorem Replaces.typed (r : Replaces I G F t σ)
    (e : slot G i = some c) (ok : I.ContextReady ctx F)
    {A : Expr} (ha : I.interpType ctx F (A.substTerm ctx.cubes t) = some (c.1.reindex σ)) :
    I.Valid (.hasType ctx ((Expr.var i).substTerm ctx.cubes t) (A.substTerm ctx.cubes t)) :=
  ⟨F, ok, _, ha, P.reindex σ c.2, r.variable e ok _⟩

variable {H : OrdinalHierarchy μ L.height} {l : Level}

theorem pull_code {j : Fin L.height} (v : H.Code B j) (f : D ⟶ B) :
    pull f (⟨_, v⟩ : Entry μ B) = ⟨_, H.subst f v⟩ :=
  pack ((H.family j).stable f) rfl

/-- The substituted expression denotes the very code whose decoding
is the pulled-back family, also after any further generalized test. -/
theorem Replaces.code (r : Replaces I G F t σ)
    (s : Slot L H G i l) (ok : I.ContextReady ctx F) (Ξ : CubeCtx) :
    ∃ a : H.Code F.1 (index L l s.allowed),
      I.TermDenotes ctx F ((H.family (index L l s.allowed)).U F.1)
        ((Expr.var i).substTerm Ξ t) a ∧
      H.decode _ a = (H.decode _ s.code).reindex σ ∧
      ∀ {V : BisimplicialSet.{u}} (g : V ⟶ F.1),
        H.decode _ (H.subst g a) = (H.decode _ s.code).reindex (g ≫ σ) := by
  refine ⟨H.subst σ s.code, ?_, H.decode_subst _ _, ?_⟩
  · have k := r.variable (c := ⟨_, s.code⟩) s.lookup ok Ξ
    erw [pull_code (H := H)] at k
    exact k
  · intro V g
    rw [H.decode_subst, H.decode_subst, RealizedTable.reindex_comp]

/-! ## Compute code substitutions and raw annotations -/

variable {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

/-- A non-variable replacement at any strictly higher level. -/
theorem lower_stable (G : Tel μ) {k : Level}
    (hl : L.Allows l) (hk : L.Allows k) (lt : index L l hl < index L k hk) :
    Stable (initial L H base) G (.univ l) ⟨_, H.lower lt G.1⟩ := by
  intro W η τ _ ctx _
  erw [pull_code (H := H), H.subst_lower]
  change (evalType L H ctx.types W (.univ l)).bind (fun X =>
    asCode H X ((H.family (index L k hk)).U W.1)) = some (H.lower lt W.1)
  rw [eval_univ hl, ← H.decode_lower lt, Option.bind_some, asCode_decode]

/-- Compute the actual raw annotation after a well-typed replacement of a
code variable. The target level is the source level, including when its
principal level is lower. No equality of distinct universe tables is assumed. -/
theorem Replaces.decoded (r : Replaces (initial L H base) G F t σ)
    (s : Slot L H G i l) (ok : (initial L H base).ContextReady ctx F)
    (slots : Slots L H ctx.types F) (typing : UniverseType L ctx.types (t i) l) :
    evalType L H ctx.types F ((Expr.var i).substTerm ctx.cubes t) =
      some ((H.decode _ s.code).reindex σ) := by
  obtain ⟨a, ha, e, _⟩ := r.code s ok ctx.cubes
  obtain ⟨_, v, ev, hv⟩ := slots.member (base := base) typing
  have eq : v = a := (initial L H base).termDenotes_unique hv ha
  exact ev.trans (congrArg some ((congrArg (H.decode _) eq).trans e))

variable {Γ : TyCtx}

/-- A syntax-only side condition on the code slots. -/
def CodeImages (L : UniverseLimits) (Γ Δ : TyCtx) (t : TermSubst) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃k : Level⦄, Γ[i]? = some (.id, .univ k) → UniverseType L Δ (t i) k

/-- Evaluate the substituted syntax itself, including variable references
under shifted annotations. -/
theorem Replaces.family (r : Replaces (initial L H base) G F t σ)
    (ok : (initial L H base).ContextReady ctx F) (src : Slots L H Γ G)
    (dst : Slots L H ctx.types F) (images : CodeImages L Γ ctx.types t)
    {A : Expr} {X : RealizedTable μ μ G.1}
    (p : UniverseType L Γ A l) (e : evalType L H Γ G A = some X) :
    UniverseType L ctx.types (A.substTerm ctx.cubes t) l ∧
    evalType L H ctx.types F (A.substTerm ctx.cubes t) = some (X.reindex σ) := by
  obtain ⟨m, pm, hm, hl, le⟩ := p
  cases pm with
  | univ j =>
    have hj : L.Allows j := ⟨hm.1, Nat.lt_of_succ_lt hm.2⟩
    have ex := Option.some.inj ((eval_univ hj).symm.trans e)
    subst X
    refine ⟨⟨_, .univ j, hm, hl, le⟩, ?_⟩
    exact (eval_univ hj).trans (congrArg some ((H.family _).stable σ).symm)
  | @var i _ h =>
    obtain ⟨v⟩ := src h
    have ex := Option.some.inj ((v.eval h).symm.trans e)
    subst X
    exact ⟨(images h).lift hl le, r.decoded v ok dst (images h)⟩

theorem Replaces.annotation_valid (r : Replaces (initial L H base) G F t σ)
    (ok : (initial L H base).ContextReady ctx F) (src : Slots L H Γ G)
    (dst : Slots L H ctx.types F) (images : CodeImages L Γ ctx.types t)
    (vars : Variables L H Γ G) {A : Expr} (e : Γ[i]? = some (.id, A)) :
    (initial L H base).Valid
      (.hasType ctx (t i) ((annotation A i).substTerm ctx.cubes t)) := by
  obtain ⟨_, X, a, u, ev, eq⟩ := vars e
  exact r.typed (A := annotation A i) (c := ⟨X, a⟩) eq ok
    (r.family ok src dst images u ev).2

theorem CodeImages.lift {Δ : TyCtx} (h : CodeImages L Γ Δ t)
    {A : Expr} {l : Level} (p : UniverseType L Γ A l) (Ξ : CubeCtx) :
    CodeImages L ((.id, A) :: Γ) ((.id, A.substTerm Ξ t) :: Δ) t.lift := by
  intro i k e
  cases i with
  | zero =>
    have eq : A = Expr.univ k := by simpa using e
    subst A
    obtain ⟨_, pm, hm, _⟩ := p
    cases pm with
    | univ =>
      exact (PrincipalLevel.var (i := 0) rfl).universeType
        ⟨hm.1, Nat.lt_of_succ_lt hm.2⟩
  | succ i =>
    have w : Γ[i]? = some (.id, Expr.univ k) := e
    obtain ⟨m, pm, hm, hk, le⟩ := h w
    rw [TermSubst.lift]
    generalize t i = a at pm ⊢
    cases pm with
    | univ j => exact ⟨_, .univ j, hm, hk, le⟩
    | @var j _ v => exact ⟨_, .var (i := j+1) v, hm, hk, le⟩

/-- Substitution preserves the selected classifier itself at the requested
level, including a lift above the principal one. -/
theorem Replaces.member (r : Replaces (initial L H base) G F t σ)
    (ok : (initial L H base).ContextReady ctx F) (src : Slots L H Γ G)
    (dst : Slots L H ctx.types F) (images : CodeImages L Γ ctx.types t)
    {A : Expr} (p : UniverseType L Γ A l) :
    ∃ (hl : L.Allows l) (a : H.Code G.1 (index L l hl)),
      evalType L H Γ G A = some (H.decode _ a) ∧
      (initial L H base).TermDenotes ctx F ((H.family (index L l hl)).U F.1)
        (A.substTerm ctx.cubes t) (H.subst σ a) ∧
      evalType L H ctx.types F (A.substTerm ctx.cubes t) =
        some (H.decode _ (H.subst σ a)) := by
  obtain ⟨hl, a, e⟩ := src.form p
  obtain ⟨p', e'⟩ := r.family ok src dst images p e
  obtain ⟨_, v, ev, hv⟩ := dst.member (base := base) p'
  have eq := e'.trans (congrArg some (H.decode_subst σ a).symm)
  have he : v = H.subst σ a := H.decode_injective _ (Option.some.inj (ev.symm.trans eq))
  exact ⟨hl, a, e, he ▸ hv, eq⟩

/-! ## Construct maps from syntax in the initial universe fragment -/

/-- The syntax-only class of replacement images handled here. A variable
keeps its actual shifted type. A universe can live at any higher level. -/
inductive Image (L : UniverseLimits) (Δ : TyCtx) : Expr → Expr → Prop where
  | var {j : ℕ} {A : Expr} : Δ[j]? = some (.id, A) →
      Image L Δ (.var j) (annotation A j)
  | lower {j k : Level} : L.Allows (.succ j) → L.Allows k →
      j.eval L.valuation < k.eval L.valuation →
      Image L Δ (.univ j) (.univ k)

def Fits (L : UniverseLimits) (Γ : TyCtx) (δ : Context) (t : TermSubst) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃A : Expr⦄, Γ[i]? = some (.id, A) →
    Image L δ.types (t i) ((annotation A i).substTerm δ.cubes t)

variable {δ : Context} {Δ : TyCtx} {A : Expr}

theorem Image.checked (h : Image L ctx.types a A) (ok : CheckedContext L ctx) :
    Derivable L (.hasType ctx a A) := by
  cases h with
  | var e => exact .var ok e
  | lower hj hk lt => exact .universeMember ok ⟨_, .univ _, hj, hk, lt⟩

theorem Image.code (h : Image L Δ a (.univ l)) (hl : L.Allows l) :
    UniverseType L Δ a l := by
  generalize e : Expr.univ l = T at h
  cases h with
  | @var j A h =>
    cases A <;> simp only [annotation, Expr.renameTerm, reduceCtorEq] at e
    cases e
    exact (PrincipalLevel.var h).universeType hl
  | lower hj hk lt =>
    cases e
    exact ⟨_, .univ _, hj, hk, lt⟩

def tail (t : TermSubst) : TermSubst := fun i => t (i+1)

theorem Fits.head (h : Fits L ((.id, A) :: Γ) δ t) :
    Image L δ.types (t 0) (A.substTerm δ.cubes (tail t)) := by
  have v := h (i := 0) (A := A) rfl
  rw [annotation, Expr.substTerm_renameTerm] at v
  exact v

theorem Fits.tail (h : Fits L ((.id, A) :: Γ) δ t) :
    Fits L Γ δ (Substitution.tail t) := by
  intro i X e
  have v := h (i := i+1) (A := X) e
  rw [annotation, Expr.substTerm_renameTerm] at v ⊢
  exact v

theorem Image.scoped (h : Image L Δ a A) (Ξ : CubeCtx) :
    a.checkScope Ξ Δ.length = true := by
  cases h with
  | var e => exact decide_eq_true (List.getElem?_eq_some_iff.mp e).choose
  | lower => rfl

theorem Fits.scoped (h : Fits L Γ δ t) (checked : CheckedTelescope L Γ) :
    t.Scoped δ.cubes Γ.length δ.types.length := by
  induction checked generalizing t with
  | nil => intro i e; exact False.elim (Nat.not_lt_zero i e)
  | cons _ _ ih =>
    intro i e
    cases i with
    | zero => exact h.head.scoped _
    | succ => exact ih h.tail (Nat.lt_of_succ_lt_succ e)

theorem Fits.checked {γ : Context} (h : Fits L γ.types (γ.retype Δ) t)
    (checked : CheckedTelescope L γ.types)
    (ok : CheckedContext L (γ.retype Δ)) : CheckedTermSubst L γ Δ t where
  target := ok
  imageTyping _ _ e := (h e).checked ok
  scopeProof := h.scoped checked

theorem Fits.codes (h : Fits L Γ δ t) (src : Slots L H Γ G) :
    CodeImages L Γ δ.types t := by
  intro i k e
  obtain ⟨s⟩ := src e
  exact (h e).code s.allowed

theorem Image.realize (h : Image L δ.types a A)
    (dst : Variables L H δ.types F) {X : RealizedTable μ μ F.1}
    (e : evalType L H δ.types F A = some X) :
    ∃ v : Section (ordinalSplit μ) X, Stable (initial L H base) F a ⟨X, v⟩ := by
  cases h with
  | var v =>
    obtain ⟨_, _, z, _, ev, eq⟩ := dst v
    have ex := Option.some.inj (ev.symm.trans e)
    subst X
    exact ⟨z, stable_var rfl eq⟩
  | @lower j k hj hk lt =>
    have h : L.Allows j := ⟨hj.1, Nat.lt_of_succ_lt hj.2⟩
    have ex := Option.some.inj ((eval_univ hk).symm.trans e)
    subst X
    exact ⟨_, lower_stable F h hk lt⟩

inductive Projects (B : BisimplicialSet.{u}) : (G : Tel μ) → (G.1 ⟶ B) → Prop where
  | base : Projects B ⟨B, .base (M := ordinalSplit μ) B⟩ (𝟙 B)
  | extend {G : Tel μ} {p : G.1 ⟶ B} (T : RealizedTable μ μ G.1) :
      Projects B G p → Projects B (push G T) (T.display.proj ≫ p)

/-- Construct the semantic substitution recursively. The only input map
is to the horizontal base of the source telescope. Each successive
component comes from interpreting an actual replacement expression. -/
theorem Fits.realize (h : Fits L Γ δ t)
    (checked : CheckedTelescope L Γ)
    (ok : (initial L H base).ContextReady δ F)
    (dst : Slots L H δ.types F) (vars : Variables L H δ.types F)
    {B : BisimplicialSet.{u}} (f : F.1 ⟶ B) :
    ∃ (G : Tel μ) (σ : F.1 ⟶ G.1), evalTel L H B Γ = some G ∧
      Slots L H Γ G ∧ Replaces (initial L H base) G F t σ ∧
      ∃ p : G.1 ⟶ B, Projects B G p ∧ σ ≫ p = f := by
  induction checked generalizing t with
  | nil =>
    let G : Tel μ := ⟨B, .base (M := ordinalSplit μ) B⟩
    refine ⟨G, f, rfl, ?_, ?_, 𝟙 B, .base, Category.comp_id _⟩
    · intro i k e
      simp at e
    · intro i c e
      cases e
  | @cons Γ A l _ p ih =>
    obtain ⟨G, σ, eval, src, r, q, proj, comp⟩ := ih h.tail
    obtain ⟨_, a, ea⟩ := src.form p
    have u := (r.family ok src dst (h.tail.codes src) p ea).2
    obtain ⟨v, sv⟩ := h.head.realize (base := base) vars u
    let T := H.decode _ a
    refine ⟨push G T, (P.pair σ T v).val, ?_, src.extend ea, ?_, T.display.proj ≫ q, .extend T proj, ?_⟩
    · simp only [evalTel, eval, Option.bind_some, ea, Option.map_some]
      rfl
    · have e : cons (t 0) (Substitution.tail t) = t := by funext i; cases i <;> rfl
      exact (congrArg (fun q => Replaces (initial L H base) (push G T) F q
        (P.pair σ T v).val) e).mp (r.cons T sv)
    · have ep : (P.pair σ T v).val ≫ T.display.proj = σ := (P.pair σ T v).property
      exact (Category.assoc (P.pair σ T v).val T.display.proj q).symm.trans
        ((congrArg (fun g => g ≫ q) ep).trans comp)

theorem CodeImages.substitute (h : CodeImages L Γ Δ t)
    (p : UniverseType L Γ A l) (Ξ : CubeCtx) :
    UniverseType L Δ (A.substTerm Ξ t) l := by
  obtain ⟨_, pm, hm, hl, le⟩ := p
  cases pm with
  | univ j => exact ⟨_, .univ j, hm, hl, le⟩
  | var e => exact (h e).lift hl le

theorem Image.asInitial (h : Image L δ.types a A) :
    Initial L δ (.hasType δ a A) := by
  cases h with
  | var e => exact .var e
  | lower hj hk lt => exact .member ⟨_, .univ _, hj, hk, lt⟩

theorem Fits.substitute {q : Judgment} (h : Fits L ctx.types (ctx.retype Δ) t)
    (codes : CodeImages L ctx.types Δ t) (d : Initial L ctx q) :
    Initial L (ctx.retype Δ) (q.substTerm Δ t) := by
  induction d with
  | context => exact .context
  | form p => exact .form (codes.substitute p _)
  | member p => exact .member (codes.substitute p _)
  | var e => exact (h e).asInitial
  | liftType _ b e ih => exact .liftType ih b e
  | liftMember _ b e ih => exact .liftMember ih b e
  | typeOfMember _ b ih => exact .typeOfMember ih b
  | memberOfType _ ih => exact .memberOfType ih

/-- A single map for all judgments over the same substitution. -/
structure Assignment (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) (ctx : Context)
    (Δ : TyCtx) (t : TermSubst) where
  source : Tel μ
  target : Tel μ
  map : target.1 ⟶ source.1
  overBase : ∃ (p : source.1 ⟶ base ctx.cubes ctx.topes) (q : target.1 ⟶ base ctx.cubes ctx.topes),
    Projects (base ctx.cubes ctx.topes) source p ∧ Projects (base ctx.cubes ctx.topes) target q ∧
      map ≫ p = q
  ready : (initial L H base).ContextReady ctx source
  ready' : (initial L H base).ContextReady (ctx.retype Δ) target
  src : Slots L H ctx.types source
  dst : Slots L H Δ target
  vars : Variables L H ctx.types source
  targetVars : Variables L H Δ target
  replaces : Replaces (initial L H base) source target t map
  codes : CodeImages L ctx.types Δ t

/-- Forget all ordinary extensions over the original cube and face base. -/
theorem baseMap {F : Tel μ} {B : BisimplicialSet.{u}} (e : evalTel L H B Δ = some F) :
    ∃ p : F.1 ⟶ B, Projects B F p := by
  induction Δ generalizing F with
  | nil =>
    cases e
    exact ⟨𝟙 B, .base⟩
  | cons hd Δ ih =>
    obtain ⟨m, A⟩ := hd
    cases m <;> simp only [evalTel, reduceCtorEq] at e
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨G, eg, eq⟩ := e
    rw [Option.map_eq_some_iff] at eq
    obtain ⟨X, _, rfl⟩ := eq
    obtain ⟨f, hf⟩ := ih eg
    exact ⟨X.display.proj ≫ f, .extend X hf⟩

theorem Fits.assign (h : Fits L ctx.types (ctx.retype Δ) t)
    (H : OrdinalHierarchy μ L.height) (base : CubeCtx → TopeCtx → BisimplicialSet.{u})
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (checked : CheckedTelescope L ctx.types) (checked' : CheckedTelescope L Δ) :
    Nonempty (Assignment L H base ctx Δ t) := by
  let B := base ctx.cubes ctx.topes
  obtain ⟨F, ef, df, dst, vf⟩ := eval_checked (H := H) B checked'
  have ok : (initial L H base).ContextReady (ctx.retype Δ) F :=
    ⟨ef, .boundedContext faces checked', df⟩
  obtain ⟨G, eg, dg, src, vg⟩ := eval_checked (H := H) B checked
  obtain ⟨p, hp⟩ := baseMap ef
  obtain ⟨G', f, eg', _, r, q, hq, comp⟩ :=
    h.realize checked ok dst vf p
  have eq := Option.some.inj (eg'.symm.trans eg)
  subst G'
  exact ⟨⟨G, F, f, ⟨q, p, hq, hp, comp⟩, ⟨eg, .boundedContext faces checked, dg⟩, ok,
    src, dst, vg, vf, r, h.codes src⟩⟩

/-- One assignment realizes all the source slots, including the actual
substituted annotation of each variable. The checked substitution,
derivability and raw model validity all refer to the same images. -/
theorem Fits.sound (h : Fits L ctx.types (ctx.retype Δ) t)
    (H : OrdinalHierarchy μ L.height) (base : CubeCtx → TopeCtx → BisimplicialSet.{u})
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (checked : CheckedTelescope L ctx.types) (checked' : CheckedTelescope L Δ) :
    CheckedTermSubst L ctx Δ t ∧
    ∃ s : Assignment L H base ctx Δ t,
      (∀ ⦃i : ℕ⦄ ⦃A : Expr⦄, ctx.types[i]? = some (.id, A) →
        (initial L H base).Valid (.hasType (ctx.retype Δ)
          (t i) ((annotation A i).substTerm ctx.cubes t))) ∧
      (∀ ⦃A : Expr⦄ ⦃l : Level⦄, UniverseType L ctx.types A l →
        ∃ (hl : L.Allows l) (a : H.Code s.source.1 (index L l hl)),
          evalType L H ctx.types s.source A = some (H.decode _ a) ∧
          (initial L H base).TermDenotes (ctx.retype Δ) s.target
            ((H.family (index L l hl)).U s.target.1)
            (A.substTerm ctx.cubes t) (H.subst s.map a) ∧
          evalType L H Δ s.target (A.substTerm ctx.cubes t) =
            some (H.decode _ (H.subst s.map a))) ∧
      ∀ ⦃q : Judgment⦄, Initial L ctx q →
        Derivable L (q.substTerm Δ t) ∧ (initial L H base).Valid (q.substTerm Δ t) := by
  obtain ⟨s⟩ := h.assign H base faces checked checked'
  refine ⟨h.checked checked s.ready'.2.1, s, ?_, ?_, ?_⟩
  · intro i A e
    exact s.replaces.annotation_valid s.ready' s.src s.dst s.codes s.vars e
  · intro A l p
    exact s.replaces.member s.ready' s.src s.dst s.codes p
  · intro q d
    exact Initial.sound H base (h.substitute s.codes d) faces checked'

/-! ## Composition -/

theorem Image.substitute {u : TermSubst} {Θ : TyCtx}
    (h : Image L δ.types a A) (v : Fits L δ.types (δ.retype Θ) u) :
    Image L Θ (a.substTerm δ.cubes u) (A.substTerm δ.cubes u) := by
  cases h with
  | var e => exact v e
  | lower hj hk lt => exact .lower hj hk lt

theorem Fits.comp {u : TermSubst} {Θ : TyCtx} (h : Fits L Γ δ t)
    (v : Fits L δ.types (δ.retype Θ) u) :
    Fits L Γ (δ.retype Θ) (fun i => (t i).substTerm δ.cubes u) := by
  intro i X e
  have eq := (h e).substitute v
  rw [Expr.substTerm_comp] at eq
  exact eq

theorem Image.pull {u : TermSubst} (h : Image L δ.types a A)
    (dst : Variables L H δ.types F) (ok : (initial L H base).ContextReady δ F)
    (ty : evalType L H δ.types F A = some b.1)
    (s : Stable (initial L H base) F a b) (v : Replaces (initial L H base) F W u τ) :
    Stable (initial L H base) W (a.substTerm δ.cubes u) (Substitution.pull τ b) := by
  obtain ⟨X, z⟩ := b
  cases h with
  | var e =>
    obtain ⟨_, _, w, _, ew, eq⟩ := dst e
    have ex := Option.some.inj (ew.symm.trans ty)
    change _ = X at ex
    subst X
    have same := (initial L H base).termDenotes_unique (s.here ok)
      ((stable_var (I := initial L H base) rfl eq).here ok)
    change z = w at same
    subst z
    exact v eq
  | @lower j k hj hk lt =>
    have hl : L.Allows j := ⟨hj.1, Nat.lt_of_succ_lt hj.2⟩
    have ex := Option.some.inj ((eval_univ hk).symm.trans ty)
    change _ = X at ex
    subst X
    have same := (initial L H base).termDenotes_unique (s.here ok)
      ((lower_stable (H := H) F hl hk lt).here ok)
    change z = _ at same
    subst z
    erw [pull_code (H := H), H.subst_lower]
    exact lower_stable W hl hk lt

private theorem slot_bound {G : Tel μ} {i : ℕ} {c : Entry μ G.1}
    (e : slot G i = some c) : i < G.2.depth := by
  obtain ⟨B, tel⟩ := G
  induction tel generalizing i with
  | base => cases e
  | @extend B tel X ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      change (tel.lookup P i).map _ = some c at e
      obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp e
      exact Nat.succ_lt_succ (ih hb)

private theorem get_id (checked : CheckedTelescope L Γ) (hi : i < Γ.length) :
    ∃ A, Γ[i]? = some (.id, A) := by
  induction checked generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons _ _ ih =>
    cases i with
    | zero => exact ⟨_, rfl⟩
    | succ => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem Assignment.comp {u : TermSubst}
    (s : Assignment L H base ctx Δ t)
    (checked : CheckedTelescope L ctx.types)
    (h : Fits L ctx.types (ctx.retype Δ) t)
    {f : W.1 ⟶ s.target.1} (v : Replaces (initial L H base) s.target W u f) :
    Replaces (initial L H base) s.source W (fun i => (t i).substTerm ctx.cubes u)
      (f ≫ s.map) := by
  intro i c e
  have b := slot_bound e
  erw [s.ready.2.2] at b
  obtain ⟨A, ha⟩ := get_id checked b
  obtain ⟨_, X, x, p, ev, ex⟩ := s.vars ha
  have eq : c = ⟨X, x⟩ := Option.some.inj (e.symm.trans ex)
  subst c
  rw [pull_comp]
  exact (h ha).pull s.targetVars s.ready'
    (s.replaces.family s.ready' s.src s.dst s.codes p ev).2 (s.replaces e) v

end
end RzkBridge.Direct.Substitution
