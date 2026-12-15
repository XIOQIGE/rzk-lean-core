import RzkBridge.DirectSubstitution
import RzkBridge.OrdinalFunctions
import RzkBridge.OrdinalPairs

/-!
# Direct interpretation of dependent type formation

The family is evaluated in the extended telescope. A product needs
closure at its own level, not an inference from finite height.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Formation

universe u
noncomputable section

open Substitution

variable {μ : Cardinal.{u}} {L : UniverseLimits} (H : OrdinalHierarchy μ L.height)
    (hμ : μ.IsInaccessible) {Γ Δ : TyCtx} {A B : Expr} {l k : Level}
    {G F : Tel μ}

/-- Each constructor uses the actual least upper level. The extra
size bound is required only for the corresponding binary operation. -/
inductive Form : TyCtx → Expr → Level → Prop where
  | basic {Γ : TyCtx} {A : Expr} {l : Level} : UniverseType L Γ A l → Form Γ A l
  | pi {Γ : TyCtx} {A B : Expr} {l k : Level} : Form Γ A l → Form ((.id, A) :: Γ) B k →
      (h : L.Allows (.max l k)) → (H.size (index L _ h)).IsInaccessible →
        Form Γ (.pi A B) (.max l k)
  | sigma {Γ : TyCtx} {A B : Expr} {l k : Level} : Form Γ A l → Form ((.id, A) :: Γ) B k →
      (h : L.Allows (.max l k)) → (H.size (index L _ h)).IsRegular →
        Form Γ (.sigma A B) (.max l k)
  | up {Γ : TyCtx} {A : Expr} {l k : Level} : Form Γ A l → L.Allows k →
      l.eval L.valuation ≤ k.eval L.valuation → Form Γ A k

def evaluate (Γ : TyCtx) (G : Tel μ) : Expr → Option (RealizedTable μ μ G.1)
  | .pi A B => (evaluate Γ G A).bind fun X =>
      (evaluate ((.id, A) :: Γ) (push G X) B).map fun Y => X.pi Y hμ
  | .sigma A B => (evaluate Γ G A).bind fun X =>
      (evaluate ((.id, A) :: Γ) (push G X) B).map fun Y => X.sigma Y hμ.isRegular
  | e => evalType L H Γ G e

variable {H hμ}

theorem basic_eval (p : UniverseType L Γ A l) :
    evaluate H hμ Γ G A = evalType L H Γ G A := by
  obtain ⟨_, pm, _⟩ := p
  cases pm <;> rfl

theorem extend_slots (s : Slots L H Γ G) {X : RealizedTable μ μ G.1}
    (e : evaluate H hμ Γ G A = some X) : Slots L H ((.id, A) :: Γ) (push G X) := by
  intro i j a
  cases i with
  | succ i =>
    obtain ⟨v⟩ := s (k := i) a
    exact ⟨v.weaken X⟩
  | zero =>
    have eq : A = Expr.univ j := by simpa using a
    subst A
    exact s.extend (A := .univ j) (T := X) e a

theorem Form.scope (d : Form H Γ A l) (Ξ : CubeCtx) :
    A.checkScope Ξ Γ.length = true := by
  induction d with
  | basic p =>
    obtain ⟨_, q, _⟩ := p
    exact q.checkScope
  | pi _ _ _ _ i j | sigma _ _ _ _ i j =>
    simp only [List.length_cons] at j
    simp [Expr.checkScope, i, j]
  | up _ _ _ i => exact i

theorem Form.erase (d : Form H Γ A l) {ctx : Context} (h : CheckedContext L ctx)
    (e : ctx.types = Γ) : Derivable L (.isType ctx A l) := by
  induction d generalizing ctx with
  | basic p => exact .typeForm h (e.symm ▸ p)
  | pi a _ b _ i j =>
    have u := i h e
    have v := a.scope ctx.cubes
    rw [← e] at v
    exact .piForm u (j (.extendContext h u v) (by simp [Context.withTerm, e])) b
  | sigma a _ b _ i j =>
    have u := i h e
    have v := a.scope ctx.cubes
    rw [← e] at v
    exact .sigmaForm u (j (.extendContext h u v) (by simp [Context.withTerm, e])) b
  | up _ b le i => exact .typeLift (i h e) b le

theorem Form.compute (d : Form H Γ A l) (s : Slots L H Γ G) :
    ∃ (h : L.Allows l) (X : RealizedTable μ μ G.1),
      evaluate H hμ Γ G A = some X ∧ X.Small (H.size (index L _ h)) := by
  induction d generalizing G with
  | basic p =>
    obtain ⟨hl, a, ev⟩ := s.form p
    exact ⟨hl, _, (basic_eval p).trans ev, ordinalDecode_small (H.le _) _⟩
  | @pi Γ A B l k _ _ h hi i j =>
    obtain ⟨hl, X, e, x⟩ := i s
    obtain ⟨hk, Y, f, y⟩ := j (extend_slots s e)
    refine ⟨h, X.pi Y hμ, ?_, X.pi_small Y hμ hi
      (x.mono (H.mono (show index L l hl ≤ index L _ h from Nat.le_max_left _ _)))
      (y.mono (H.mono (show index L k hk ≤ index L _ h from Nat.le_max_right _ _)))⟩
    rw [evaluate, e, Option.bind_some, f, Option.map_some]
  | @sigma Γ A B l k _ _ h hi i j =>
    obtain ⟨hl, X, e, x⟩ := i s
    obtain ⟨hk, Y, f, y⟩ := j (extend_slots s e)
    refine ⟨h, X.sigma Y hμ.isRegular, ?_, X.sigma_small Y hμ.isRegular hi
      (x.mono (H.mono (show index L l hl ≤ index L _ h from Nat.le_max_left _ _)))
      (y.mono (H.mono (show index L k hk ≤ index L _ h from Nat.le_max_right _ _)))⟩
    rw [evaluate, e, Option.bind_some, f, Option.map_some]
  | up _ hk le i =>
    obtain ⟨hl, X, e, x⟩ := i s
    exact ⟨hk, X, e, x.mono (H.mono le)⟩

theorem Form.codeLift (d : Form H Γ A l) {t : TermSubst}
    (r : CodeImages L Γ Δ t) (Ξ : CubeCtx) :
    CodeImages L ((.id, A) :: Γ) ((.id, A.substTerm Ξ t) :: Δ) t.lift := by
  induction d with
  | basic p => exact r.lift p Ξ
  | up _ _ _ i => exact i r
  | pi | sigma =>
    intro i k e
    cases i with
    | zero => cases e
    | succ i =>
      obtain ⟨m, pm, hm, hk, le⟩ := r (i := i) e
      rw [TermSubst.lift]
      generalize t i = a at pm ⊢
      cases pm with
      | univ j => exact ⟨_, .univ j, hm, hk, le⟩
      | @var j _ v => exact ⟨_, .var (i := j+1) v, hm, hk, le⟩

variable {σ : F.1 ⟶ G.1} {t : TermSubst} {Ξ : CubeCtx}

/-- The raw images of code variables are typed in the target. Their
evaluated types are exactly the decoded pullbacks. -/
structure Moves (H : OrdinalHierarchy μ L.height) (Γ Δ : TyCtx) (G F : Tel μ)
    (t : TermSubst) (σ : F.1 ⟶ G.1) : Prop where
  src : Slots L H Γ G
  dst : Slots L H Δ F
  codes : CodeImages L Γ Δ t
  decoded : ∀ ⦃i : ℕ⦄ ⦃l : Level⦄, Γ[i]? = some (.id, .univ l) →
    ∀ v : Slot L H G i l, evalType L H Δ F (t i) = some ((H.decode _ v.code).reindex σ)

theorem moves_assignment {ctx : Context} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    (s : Assignment L H base ctx Δ t) :
    Moves H ctx.types Δ s.source s.target t s.map where
  src := s.src
  dst := s.dst
  codes := s.codes
  decoded _ _ e v := s.replaces.decoded v s.ready' s.dst (s.codes e)

theorem Moves.renaming {ρ : TermRenaming} (r : Renames G F ρ σ)
    (src : Slots L H Γ G) (dst : Slots L H Δ F)
    (ann : ∀ ⦃i : ℕ⦄ ⦃l : Level⦄, Γ[i]? = some (.id, .univ l) →
      Δ[ρ i]? = some (.id, .univ l)) :
    Moves H Γ Δ G F (fun i => .var (ρ i)) σ where
  src := src
  dst := dst
  codes := by
    intro i l e
    obtain ⟨v⟩ := src e
    exact (PrincipalLevel.var (ann e)).universeType v.allowed
  decoded := by
    intro i l e v
    have h := r (i := i) (b := ⟨_, v.code⟩) v.lookup
    rw [pull_code (H := H)] at h
    let w : Slot L H F (ρ i) l := ⟨v.allowed, H.subst σ v.code, h⟩
    exact (w.eval (ann e)).trans (congrArg some (H.decode_subst σ v.code))

theorem Moves.basic (m : Moves H Γ Δ G F t σ)
    {X : RealizedTable μ μ G.1} (p : UniverseType L Γ A l)
    (e : evaluate H hμ Γ G A = some X) :
    evaluate H hμ Δ F (A.substTerm Ξ t) = some (X.reindex σ) := by
  rw [basic_eval (m.codes.substitute p Ξ)]
  rw [basic_eval p] at e
  obtain ⟨_, pm, hm, _⟩ := p
  cases pm with
  | univ j =>
    have hj : L.Allows j := ⟨hm.1, Nat.lt_of_succ_lt hm.2⟩
    have ex := Option.some.inj ((eval_univ hj).symm.trans e)
    subst X
    exact (eval_univ hj).trans (congrArg some ((H.family _).stable σ).symm)
  | var h =>
    obtain ⟨v⟩ := m.src h
    have ex := Option.some.inj ((v.eval h).symm.trans e)
    subst X
    exact m.decoded h v

theorem Moves.lift (m : Moves H Γ Δ G F t σ) {X : RealizedTable μ μ G.1}
    (p : Form H Γ A l) (e : evaluate H hμ Γ G A = some X)
    (f : evaluate H hμ Δ F (A.substTerm Ξ t) = some (X.reindex σ)) :
    Moves H ((.id, A) :: Γ) ((.id, A.substTerm Ξ t) :: Δ) (push G X)
      (push F (X.reindex σ)) t.lift ((ordinalComprehension μ).square σ X).map := by
  refine ⟨extend_slots m.src e, extend_slots m.dst f, p.codeLift m.codes Ξ, ?_⟩
  intro i k eq v
  let S := (ordinalComprehension μ).square σ X
  cases i with
  | zero =>
    have ea : A = Expr.univ k := by simpa using eq
    have hit : top X = (⟨_, v.code⟩ : Entry μ X.display.total) :=
      Option.some.inj v.lookup
    have next := top_square σ X
    erw [hit, pull_code (H := H)] at next
    let w : Slot L H (push F (X.reindex σ)) 0 k :=
      ⟨v.allowed, H.subst S.map v.code, congrArg some next.symm⟩
    have a : ((Modality.id, A.substTerm Ξ t) :: Δ)[0]? = some (.id, .univ k) := by
      rw [ea]
      rfl
    exact (w.eval a).trans (congrArg some (H.decode_subst S.map v.code))
  | succ i =>
    have a : Γ[i]? = some (.id, Expr.univ k) := eq
    obtain ⟨w⟩ := m.src a
    have h := v.eval eq
    have hs := w.eval_weaken (A := A) X a
    have eqv := Option.some.inj (h.symm.trans hs)
    have u := (Slots.weaken m.dst (C := A.substTerm Ξ t) (X.reindex σ) (m.codes a)
      (m.decoded a w)).2
    have square : ((H.decode _ w.code).reindex X.display.proj).reindex S.map =
        ((H.decode _ w.code).reindex σ).reindex (X.reindex σ).display.proj :=
      Comprehension.typeAlongSquare S.commutes (H.decode _ w.code)
    erw [eqv, square]
    exact u

/-- Typing is preserved with the actual raw lifted substitution in the binder. -/
theorem Form.substitute (d : Form H Γ A l) (r : CodeImages L Γ Δ t) :
    Form H Δ (A.substTerm Ξ t) l := by
  induction d generalizing Δ t with
  | basic p => exact .basic (r.substitute p Ξ)
  | pi a _ h hi i j => exact .pi (i r) (j (a.codeLift r Ξ)) h hi
  | sigma a _ h hi i j => exact .sigma (i r) (j (a.codeLift r Ξ)) h hi
  | up _ h le i => exact .up (i r) h le

theorem Form.natural (d : Form H Γ A l) (m : Moves H Γ Δ G F t σ)
    {X : RealizedTable μ μ G.1} (e : evaluate H hμ Γ G A = some X) :
    evaluate H hμ Δ F (A.substTerm Ξ t) = some (X.reindex σ) := by
  induction d generalizing Δ t G F X with
  | basic p => exact m.basic p e
  | up _ _ _ i => exact i m e
  | pi a b _ _ i j =>
    obtain ⟨_, U, u, _⟩ := a.compute (hμ := hμ) m.src
    obtain ⟨_, V, v, _⟩ := b.compute (hμ := hμ) (extend_slots m.src u)
    rw [evaluate, u, Option.bind_some, v, Option.map_some, Option.some.injEq] at e
    subst X
    have w := i m u
    have y := j (m.lift a u w) v
    rw [Expr.substTerm, evaluate, w, Option.bind_some, y, Option.map_some,
      RealizedTable.pi_reindex]
    rfl
  | sigma a b _ _ i j =>
    obtain ⟨_, U, u, _⟩ := a.compute (hμ := hμ) m.src
    obtain ⟨_, V, v, _⟩ := b.compute (hμ := hμ) (extend_slots m.src u)
    rw [evaluate, u, Option.bind_some, v, Option.map_some, Option.some.injEq] at e
    subst X
    have w := i m u
    have y := j (m.lift a u w) v
    rw [Expr.substTerm, evaluate, w, Option.bind_some, y, Option.map_some,
      RealizedTable.sigma_reindex]
    rfl

/-- Coherent semantics for all ordinary dependent contexts of this grammar. -/
inductive Telescope (H : OrdinalHierarchy μ L.height) : TyCtx → Prop where
  | nil : Telescope H []
  | extend {Γ : TyCtx} {A : Expr} {l : Level} :
      Telescope H Γ → Form H Γ A l → Telescope H ((.id, A) :: Γ)

variable (H hμ)

def telescope (B : BisimplicialSet.{u}) : TyCtx → Option (Tel μ)
  | [] => some ⟨B, .base (M := ordinalSplit μ) B⟩
  | (.id, A) :: Γ => (telescope B Γ).bind fun G => (evaluate H hμ Γ G A).map (push G)
  | _ => none

def model (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) :
    PartialInterpretation (ordinary μ) L where
  comprehension := ordinalComprehension μ
  universes := H.decoded _ rfl
  values := H.cumulativeValues
  interpCtx ctx := telescope H hμ (base ctx.cubes ctx.topes) ctx.types
  interpType ctx G := evaluate H hμ ctx.types G
  interpOtherTerm ctx G T e := (evaluate H hμ ctx.types G e).bind (fun X => asCode H X T)
  interpCoercion _ _ _ _ _ := none

variable {H hμ} {ctx : Context} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

theorem Telescope.checked (d : Telescope H Γ)
    (e : ctx.types = Γ) (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true) :
    CheckedContext L ctx := by
  induction d generalizing ctx with
  | nil =>
    exact .boundedContext faces (e.symm ▸ CheckedTelescope.nil)
  | @extend Γ A l _ a ih =>
    have c := ih (ctx := ctx.retype Γ) rfl faces
    have ex : ctx = (ctx.retype Γ).withTerm A := by
      cases ctx
      simp_all only [Context.retype, Context.withTerm]
    rw [ex]
    exact .extendContext c (a.erase c rfl) (a.scope _)

theorem Form.weakening (a : Form H Γ A l) {X : RealizedTable μ μ G.1}
    (src : Slots L H Γ G) (e : evaluate H hμ Γ G A = some X)
    {T : RealizedTable μ μ G.1} (dst : Slots L H ((.id, B) :: Γ) (push G T)) :
    Form H ((.id, B) :: Γ) (A.renameTerm Nat.succ) l ∧
      evaluate H hμ ((.id, B) :: Γ) (push G T) (A.renameTerm Nat.succ) =
        some (X.reindex T.display.proj) := by
  have m := Moves.renaming (Renames.drop G T) src dst (by intro i j h; exact h)
  have eq : A.renameTerm Nat.succ = A.substTerm [] (fun i => .var (i+1)) := by
    rw [← Expr.substTerm_id (A.renameTerm Nat.succ) [], Expr.substTerm_renameTerm]
  rw [eq]
  exact ⟨a.substitute m.codes, a.natural m e⟩

def Declarations (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (Γ : TyCtx) (G : Tel μ) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃A : Expr⦄, Γ[i]? = some (.id, A) →
    ∃ (l : Level) (v : Entry μ G.1), Form H Γ (annotation A i) l ∧
      evaluate H hμ Γ G (annotation A i) = some v.1 ∧ slot G i = some v

theorem Declarations.extend (vars : Declarations H hμ Γ G) (s : Slots L H Γ G)
    {X : RealizedTable μ μ G.1} (a : Form H Γ A l) (e : evaluate H hμ Γ G A = some X) :
    Declarations H hμ ((.id, A) :: Γ) (push G X) := by
  have dst : Slots L H ((.id, A) :: Γ) (push G X) := extend_slots s e
  intro i B hb
  cases i with
  | zero =>
    have eq : A = B := by simpa using hb
    subst B
    have w := a.weakening s e dst
    exact ⟨_, top X, w.1, w.2, rfl⟩
  | succ i =>
    obtain ⟨k, v, b, f, r⟩ := vars (i := i) hb
    have w := b.weakening s f dst
    have eq : (annotation B i).renameTerm Nat.succ = annotation B (i+1) := by
      rw [annotation, Expr.renameTerm_comp]
      rfl
    rw [eq] at w
    exact ⟨k, pull X.display.proj v, w.1, w.2, (Renames.drop G X) r⟩

theorem Telescope.compute (d : Telescope H Γ) (B : BisimplicialSet.{u}) :
    ∃ G : Tel μ, telescope H hμ B Γ = some G ∧ G.2.depth = Γ.length ∧
      Slots L H Γ G ∧ Declarations H hμ Γ G := by
  induction d with
  | nil =>
    refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> intro i l e <;> simp at e
  | extend _ a ih =>
    obtain ⟨G, e, dep, slots, vars⟩ := ih
    obtain ⟨_, X, u, _⟩ := a.compute (hμ := hμ) slots
    refine ⟨push G X, ?_, congrArg Nat.succ dep, extend_slots slots u, vars.extend slots a u⟩
    rw [telescope, e, Option.bind_some, u, Option.map_some]

theorem Telescope.ready (d : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true) :
    ∃ G : Tel μ, (model H hμ base).ContextReady ctx G ∧ Slots L H ctx.types G ∧
      Declarations H hμ ctx.types G := by
  obtain ⟨G, e, dep, s, v⟩ := d.compute (hμ := hμ) (base ctx.cubes ctx.topes)
  exact ⟨G, ⟨e, d.checked rfl faces, dep⟩, s, v⟩

private theorem variable_form (d : Form H Γ A l) {i : ℕ} (eq : A = .var i) :
    UniverseType L Γ A l := by
  induction d with
  | basic p => exact p
  | pi | sigma => cases eq
  | up _ h le ih => exact (ih eq).lift h le

theorem Form.classify (d : Form H ctx.types A l) (s : Slots L H ctx.types G) :
    ∃ (h : L.Allows l) (a : H.Code G.1 (index L l h)),
      evaluate H hμ ctx.types G A = some (H.decode _ a) ∧
      (model H hμ base).TermDenotes ctx G ((H.family (index L l h)).U G.1) A a ∧
      ∀ {D : BisimplicialSet.{u}} (g : D ⟶ G.1),
        H.decode _ (H.subst g a) = (H.decode _ a).reindex g := by
  by_cases v : ∃ i, A = .var i
  · obtain ⟨i, rfl⟩ := v
    have p := variable_form d rfl
    obtain ⟨h, a, e, den⟩ := s.member (base := base) p
    exact ⟨h, a, (basic_eval p).trans e, den, fun g => H.decode_subst g a⟩
  obtain ⟨h, X, e, small⟩ := d.compute (hμ := hμ) s
  let a := H.name (index L _ h) X small
  have eq := e.trans (congrArg some (H.decode_name _ small).symm)
  refine ⟨h, a, eq, ?_, fun g => H.decode_subst g a⟩
  have raw : (model H hμ base).interpOtherTerm ctx G ((H.family (index L _ h)).U G.1) A =
      some a := by
    change (evaluate H hμ ctx.types G A).bind (fun T =>
      asCode H T ((H.family (index L _ h)).U G.1)) = some a
    rw [eq, Option.bind_some, asCode_decode]
  cases A <;> first | exact raw | exact (v ⟨_, rfl⟩).elim

theorem Form.sound (d : Form H ctx.types A l) (c : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true) :
    (Derivable L (.isType ctx A l) ∧ (model H hμ base).Valid (.isType ctx A l)) ∧
    (Derivable L (.hasType ctx A (.univ l)) ∧
      (model H hμ base).Valid (.hasType ctx A (.univ l))) := by
  obtain ⟨G, ok, s, _⟩ := c.ready (base := base) (hμ := hμ) faces
  have a := d.erase ok.2.1 rfl
  obtain ⟨h, v, e, den, _⟩ := d.classify (hμ := hμ) (base := base) s
  have u : evaluate H hμ ctx.types G (.univ l) = some ((H.family (index L _ h)).U G.1) :=
    eval_univ h
  exact ⟨⟨a, G, ok, _, e, h.1, index L l h, rfl, ordinalDecode_small (H.le _) _⟩,
    .memberOfType a, G, ok, _, u, v, den⟩

theorem Telescope.variable_valid (c : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    {i : ℕ} (e : ctx.types[i]? = some (.id, A)) :
    Derivable L (.hasType ctx (.var i) (annotation A i)) ∧
    (model H hμ base).Valid (.hasType ctx (.var i) (annotation A i)) := by
  obtain ⟨G, ok, _, v⟩ := c.ready (base := base) (hμ := hμ) faces
  obtain ⟨_, b, _, ev, hit⟩ := v e
  exact ⟨.var ok.2.1 e, (model H hμ base).valid_variable ok ev (a := b.2) hit⟩

theorem Moves.lift_id (m : Moves H Γ Γ G F Expr.var σ) {X : RealizedTable μ μ G.1}
    (p : Form H Γ A l) (e : evaluate H hμ Γ G A = some X) :
    Moves H ((.id, A) :: Γ) ((.id, A) :: Γ) (push G X)
      (push F (X.reindex σ)) Expr.var ((ordinalComprehension μ).square σ X).map := by
  have h := m.lift p e (p.natural (Ξ := []) m e)
  have eq : TermSubst.lift Expr.var = Expr.var := by funext i; cases i <;> rfl
  rw [Expr.substTerm_id, eq] at h
  exact h

/-- The chosen comparison over an arbitrary map between horizontal bases
is obtained by retaining each dependent argument in turn. -/
theorem Telescope.cartesian (d : Telescope H Γ) {B D : BisimplicialSet.{u}} (f : D ⟶ B) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ B) (q : F.1 ⟶ D),
      telescope H hμ B Γ = some G ∧ telescope H hμ D Γ = some F ∧
      Projects B G p ∧ Projects D F q ∧ IsPullback σ q p f ∧
      Renames G F id σ ∧ Moves H Γ Γ G F Expr.var σ := by
  induction d with
  | nil =>
    let G : Tel μ := ⟨B, .base (M := ordinalSplit μ) B⟩
    let F : Tel μ := ⟨D, .base (M := ordinalSplit μ) D⟩
    have r : Renames G F id f := by intro i b e; cases e
    refine ⟨G, F, f, 𝟙 _, 𝟙 _, rfl, rfl, .base, .base, IsPullback.of_vert_isIso ⟨by simp⟩, r, ?_⟩
    exact Moves.renaming r (by intro i l e; cases e) (by intro i l e; cases e)
      (by intro i l e; exact e)
  | extend _ a ih =>
    obtain ⟨G, F, σ, p, q, g, d, pp, qq, h, r, m⟩ := ih
    obtain ⟨_, X, e, _⟩ := a.compute (hμ := hμ) m.src
    have w := a.natural (Ξ := []) m e
    rw [Expr.substTerm_id] at w
    let S := (ordinalComprehension μ).square σ X
    refine ⟨push G X, push F (X.reindex σ), S.map, X.display.proj ≫ p,
      (X.reindex σ).display.proj ≫ q, ?_, ?_, .extend _ pp, .extend _ qq, ?_, ?_,
      m.lift_id a e⟩
    · rw [telescope, g, Option.bind_some, e, Option.map_some]
    · rw [telescope, d, Option.bind_some, w, Option.map_some]
    · exact (X.display_reindex σ).paste_vert h
    · have eq : TermRenaming.lift id = id := by funext i; cases i <;> rfl
      have next := r.lift X
      rw [eq] at next
      exact next

theorem Telescope.change (d : Telescope H Γ) {B D : BisimplicialSet.{u}} (f : D ⟶ B) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ B) (q : F.1 ⟶ D),
      telescope H hμ B Γ = some G ∧ telescope H hμ D Γ = some F ∧
      Projects B G p ∧ Projects D F q ∧ σ ≫ p = q ≫ f ∧
      Renames G F id σ ∧ Moves H Γ Γ G F Expr.var σ := by
  obtain ⟨G, F, σ, p, q, g, e, a, b, h, r, m⟩ := d.cartesian (hμ := hμ) f
  exact ⟨G, F, σ, p, q, g, e, a, b, h.w, r, m⟩

/-- The selected classifiers agree at the actual finite level in the two
raw contexts, even when a cumulative lift raised that level. -/
theorem Form.classify_natural {δ : Context} (d : Form H ctx.types A l)
    (m : Moves H ctx.types δ.types G F t σ) :
    ∃ (h : L.Allows l) (a : H.Code G.1 (index L l h)),
      (model H hμ base).TermDenotes ctx G ((H.family (index L l h)).U G.1) A a ∧
      (model H hμ base).TermDenotes δ F ((H.family (index L l h)).U F.1)
        (A.substTerm ctx.cubes t) (H.subst σ a) ∧
      (model H hμ base).interpType ctx G A = some (H.decode _ a) ∧
      (model H hμ base).interpType δ F (A.substTerm ctx.cubes t) =
        some ((H.decode _ a).reindex σ) := by
  obtain ⟨h, a, ev, den, _⟩ := d.classify (base := base) (hμ := hμ) m.src
  have e := d.natural (Ξ := ctx.cubes) m ev
  obtain ⟨_, b, eq, den', _⟩ :=
    (d.substitute (Ξ := ctx.cubes) m.codes).classify (ctx := δ) (base := base) (hμ := hμ) m.dst
  have v : b = H.subst σ a :=
    H.decode_injective _ ((Option.some.inj (eq.symm.trans e)).trans (H.decode_subst σ a).symm)
  exact ⟨h, a, den, v ▸ den', ev, e⟩

/-- Specialize raw formation to a fitted simultaneous substitution.
Its source and target telescope computations agree with the extended
model on their shared initial fragment. -/
theorem telescope_initial (d : CheckedTelescope L Γ) (B : BisimplicialSet.{u}) :
    telescope H hμ B Γ = evalTel L H B Γ := by
  induction d with
  | nil => rfl
  | @cons Γ A l c p ih =>
    obtain ⟨G, e, _⟩ := eval_checked (H := H) B c
    rw [telescope, ih, evalTel, e, Option.bind_some, Option.bind_some, basic_eval p]
    rfl

/-- A fitted substitution computes both sides in the formation interpreter,
including lifted substitutions under arbitrarily many binders. -/
theorem Form.fitted (d : Form H ctx.types A l)
    (fit : Fits L ctx.types (ctx.retype Δ) t)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (c : CheckedTelescope L ctx.types) (c' : CheckedTelescope L Δ) :
    ∃ s : Assignment L H base ctx Δ t,
      (model H hμ base).ContextReady ctx s.source ∧
      (model H hμ base).ContextReady (ctx.retype Δ) s.target ∧
      ∃ X : RealizedTable μ μ s.source.1,
        (model H hμ base).interpType ctx s.source A = some X ∧
        (model H hμ base).interpType (ctx.retype Δ) s.target (A.substTerm ctx.cubes t) =
          some (X.reindex s.map) := by
  obtain ⟨s⟩ := fit.assign H base faces c c'
  have m := moves_assignment s
  obtain ⟨_, X, e, _⟩ := d.compute (hμ := hμ) m.src
  exact ⟨s, ⟨(telescope_initial c _).trans s.ready.1, s.ready.2⟩,
    ⟨(telescope_initial c' _).trans s.ready'.1, s.ready'.2⟩,
    X, e, d.natural m e⟩

end
end RzkBridge.Direct.Formation
