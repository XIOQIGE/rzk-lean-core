import RzkBridge.DirectFaces

/-!
# Typed ordinary substitution images

A supported component is typed in the full target context at its
substituted prefix type. Pairing its computed section with the prefix
map extends the telescope map over the chosen shape base.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.OrdinaryImages

open Formation Substitution

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {Ξ : CubeCtx} {Γ Δ : TyCtx} {A : Expr}
    {t : TermSubst} {keys : Terms.Hints}

/-- The component derivations use the actual shifted declarations.
Hints must remain usable under further code-preserving renamings.
Universe binders retain the variable images of the supported code grammar. -/
def Fits (H : OrdinalHierarchy μ L.height) (keys : Terms.Hints) (Ξ : CubeCtx)
    (Γ Δ : TyCtx) (t : TermSubst) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃A : Expr⦄, Γ[i]? = some (.id, A) →
    Terms.Typing H keys Ξ Δ (t i) ((annotation A i).substTerm Ξ t) ∧
    Terms.Portable keys keys Ξ Δ (t i) ∧ Terms.Admissible Δ A (t i)

private theorem Fits.head (h : Fits H keys Ξ ((.id, A) :: Γ) Δ t) :
    Terms.Typing H keys Ξ Δ (t 0) (A.substTerm Ξ (tail t)) := by
  have e := (h (i := 0) rfl).1
  rw [annotation, Expr.substTerm_renameTerm] at e
  exact e

private theorem Fits.tail (h : Fits H keys Ξ ((.id, A) :: Γ) Δ t) :
    Fits H keys Ξ Γ Δ (Substitution.tail t) := by
  intro i X e
  have v := h (i := i+1) e
  rw [annotation, Expr.substTerm_renameTerm] at v ⊢
  exact v

/-- The supported ordinary term grammar checks scope in its typing context. -/
theorem _root_.RzkBridge.Direct.Terms.Typing.scope {a T : Expr} (h : Terms.Typing H keys Ξ Δ a T) :
    a.checkScope Ξ Δ.length = true := by
  induction h with
  | var e => exact decide_eq_true (List.getElem?_eq_some_iff.mp e).choose
  | lam dom _ _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨dom.scope Ξ, ih⟩
  | app _ _ _ _ _ _ ih jh | pair _ _ _ _ _ _ ih jh =>
    simp [Expr.checkScope, ih, jh]
  | fst _ _ _ _ ih | snd _ _ _ _ _ ih => exact ih

private theorem Fits.scoped (h : Fits H keys Ξ Γ Δ t) (src : Telescope H Γ) :
    t.Scoped Ξ Γ.length Δ.length := by
  induction src generalizing t with
  | nil => intro i e; exact False.elim (Nat.not_lt_zero i e)
  | extend _ _ ih =>
    intro i e
    cases i with
    | zero => exact h.head.scope
    | succ i => exact ih h.tail (Nat.lt_of_succ_lt_succ e)

/-- The ordinary component judgments give the existing checked substitution
with its original scoping and typing requirements. -/
theorem Fits.checked {γ : Context} (h : Fits H keys γ.cubes γ.types Δ t)
    (src : Telescope H γ.types) (ok : CheckedContext L (γ.retype Δ)) :
    CheckedTermSubst L γ Δ t where
  target := ok
  scopeProof := h.scoped src
  imageTyping _ _ e := (h e).1.erase ok rfl rfl

private theorem Fits.moves {G F : Tel μ} {σ : F.1 ⟶ G.1}
    (h : Fits H keys Ξ Γ Δ t) (src : Slots L H Γ G) (dst : Slots L H Δ F)
    (images : Terms.Images H large keys G F Δ t σ) : Moves H Γ Δ G F t σ where
  src := src
  dst := dst
  codes := by
    intro i l e
    obtain ⟨j, ej, hj⟩ := (h e).2.2 rfl
    obtain ⟨s⟩ := src e
    rw [ej]
    exact (PrincipalLevel.var hj).universeType s.allowed
  decoded := by
    intro i l e s
    obtain ⟨j, ej, hj⟩ := (h e).2.2 rfl
    have hit := images.here dst (i := i) s.lookup
    rw [ej, Terms.run, pull_code (H := H)] at hit
    let v : Slot L H F j l := ⟨s.allowed, H.subst σ s.code, hit⟩
    rw [ej, v.eval hj, H.decode_subst]

private theorem Fits.realize (h : Fits H keys Ξ Γ Δ t) (src : Telescope H Γ)
    {F : Tel μ} (dst : Slots L H Δ F) (vars : Declarations H large Δ F)
    {B : BisimplicialSet.{u}} (f : F.1 ⟶ B) :
    ∃ (G : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ B),
      telescope H large B Γ = some G ∧ Projects B G p ∧ σ ≫ p = f ∧
      Moves H Γ Δ G F t σ ∧ Terms.Images H large keys G F Δ t σ := by
  induction src generalizing t with
  | nil =>
    let G : Tel μ := ⟨B, .base (M := ordinalSplit μ) B⟩
    have images : Terms.Images H large keys G F Δ t f := by intro i z e; cases e
    exact ⟨G, f, 𝟙 B, rfl, .base, Category.comp_id _, h.moves (by intro i l e; cases e)
      dst images, images⟩
  | @extend Γ A l _ a ih =>
    obtain ⟨G, σ, p, e, proj, comp, m, images⟩ := ih h.tail
    obtain ⟨_, X, eval, _⟩ := a.compute (hμ := large) m.src
    have ty := a.natural (Ξ := Ξ) m eval
    obtain ⟨_, computed⟩ := h.head.compute dst vars
    obtain ⟨v, term⟩ := computed.atType ty
    let τ := (ordinalComprehension μ).pair σ X v
    have sq : τ.val ≫ X.display.proj = σ := τ.property
    have next : Terms.Images H large keys (push G X) F Δ t τ.val := by
      intro i z hit W Θ ρ k slots renames codes
      cases i with
      | zero =>
        have eq : top X = z := Option.some.inj hit
        erw [← eq, top_pair σ X v]
        exact h.head.rename vars dst slots renames codes ((h (i := 0) rfl).2.1 codes) term
      | succ i =>
        erw [slot_succ, Option.map_eq_some_iff] at hit
        obtain ⟨b, hb, rfl⟩ := hit
        erw [← pull_comp X.display.proj τ.val, sq]
        exact images hb slots renames codes
    refine ⟨push G X, τ.val, X.display.proj ≫ p, ?_, .extend X proj, ?_,
      h.moves (extend_slots m.src eval) dst next, next⟩
    · rw [telescope, e, Option.bind_some, eval, Option.map_some]
    · rw [← Category.assoc, sq, comp]

/-- Construct the substitution on the two computed ordinary telescopes
over an arbitrary map of bases. The generalized-test image equations
and code movement are obtained from the component syntax. -/
theorem Fits.over (h : Fits H keys Ξ Γ Δ t) (src : Telescope H Γ) (dst : Telescope H Δ)
    {B D : BisimplicialSet.{u}} (f : D ⟶ B) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ B) (q : F.1 ⟶ D),
      telescope H large B Γ = some G ∧ telescope H large D Δ = some F ∧
      Projects B G p ∧ Projects D F q ∧ σ ≫ p = q ≫ f ∧
      Moves H Γ Δ G F t σ ∧ Terms.Images H large keys G F Δ t σ := by
  obtain ⟨_, F, _, _, q, _, e, _, proj, _, _, m⟩ := dst.cartesian (hμ := large) (𝟙 D)
  obtain ⟨F', e', _, _, vars⟩ := dst.compute (hμ := large) D
  have same := Option.some.inj (e'.symm.trans e)
  subst F'
  obtain ⟨G, σ, p, hit, pr, sq, moves, images⟩ := h.realize src m.dst vars (q ≫ f)
  exact ⟨G, F, σ, p, q, hit, e, pr, proj, sq, moves, images⟩

end
end RzkBridge.Direct.OrdinaryImages

namespace RzkBridge.Direct.Shapes

open Formation Substitution Restricted

noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {hints : Terms.Hints} {γ : Context} {Δ : TyCtx}
    {t : TermSubst} {φ : Tope} {A x : Expr} {l : Level}

/-- Soundness of the existing named restriction action with the ordinary
substitution map, face images and checked substitution constructed from syntax. -/
theorem actionSoundOfImages
    (r : Rule H large hints (faces H large) base γ A φ x l)
    (dst : Telescope H Δ) (h : OrdinaryImages.Fits H hints γ.cubes γ.types Δ t)
    (labels : Labels hints hints (γ.withFace φ) Δ t x) :
    let R := Expr.restrict A φ x
    let j := Judgment.isType γ R l
    let k := Judgment.subType γ R A (.lam R (.var 0))
    let I := combined (L := L) H large hints
    (Derivable L j ∧ I.Valid j ∧ Derivable L (j.substTerm Δ t) ∧ I.Valid (j.substTerm Δ t)) ∧
    (Derivable L k ∧ I.Valid k ∧ Derivable L (k.substTerm Δ t) ∧ I.Valid (k.substTerm Δ t)) := by
  obtain ⟨G, F, σ, p, q, e, f, proj, pr, over, moves, images⟩ :=
    h.over (large := large) r.tel dst (𝟙 (base γ.cubes γ.topes))
  obtain ⟨_, rfl⟩ := projects proj
  obtain ⟨_, rfl⟩ := projects pr
  rw [Category.comp_id] at over
  exact actionSound r dst e f over moves images labels
    (h.checked r.tel (dst.checked rfl r.scope))

end
end RzkBridge.Direct.Shapes
