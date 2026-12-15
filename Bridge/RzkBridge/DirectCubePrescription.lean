import RzkBridge.DirectRestrictedLift
import RzkBridge.DirectNested
import RzkBridge.DirectActions

/-!
# Ordinary prescriptions under simultaneous shape and term substitution

The ordinary substitution map and the cartesian change of shape base give
one map of telescopes. To recompute the restriction, evaluate the ordinary
prescription on the named face selected over the changed shape context.
`Nested.mixed` uses the `LocalBranches` reader. `RestrictedLift.ofImages`
lifts ordinary images through a restriction over a fixed shape base.
-/

open CategoryTheory Limits RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.CubePrescription

open Formation Substitution Restricted Shapes

noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {hints : Terms.Hints} {γ : Context} {Ξ Ω : CubeCtx}
    {Γ Δ : TyCtx} {t : TermSubst} {φ : Tope} {A x : Expr} {l : Level}

private def ConstantImages (t : TermSubst) (θ : CubeSubst Ω Ξ) (n : ℕ) : Prop :=
  ∀ ⦃i : ℕ⦄, i < n → (t i).substCube θ = t i

private theorem ConstantImages.lift {θ : CubeSubst Ω Ξ} {n : ℕ}
    (h : ConstantImages t θ n) : ConstantImages t.lift θ (n + 1) := by
  intro i e
  cases i with
  | zero => rfl
  | succ i =>
    simp only [TermSubst.lift, Expr.renameTerm_substCube, h (Nat.lt_of_succ_lt_succ e)]

private theorem form_subst_constant (a : Form H Γ A l) (θ : CubeSubst Ω Ξ)
    (h : ConstantImages t θ Γ.length) :
    (A.substTerm Ξ t).substCube θ = A.substTerm Ξ t := by
  induction a generalizing t with
  | basic p =>
    obtain ⟨_, q, _⟩ := p
    cases q with
    | univ => rfl
    | var e => exact h (List.getElem?_eq_some_iff.mp e).choose
  | pi _ _ _ _ a b | sigma _ _ _ _ a b =>
    simp only [Expr.substTerm, Expr.substCube, a h, b h.lift]
  | up _ _ _ a => exact a h

private theorem term_subst_constant (d : Terms.Typing H hints Ξ Γ x A) (θ : CubeSubst Ω Ξ)
    (h : ConstantImages t θ Γ.length) :
    (x.substTerm Ξ t).substCube θ = x.substTerm Ξ t := by
  induction d generalizing t with
  | var e => exact h (List.getElem?_eq_some_iff.mp e).choose
  | lam a _ _ ih => simp only [Expr.substTerm, Expr.substCube, form_subst_constant a θ h, ih h.lift]
  | app _ _ _ _ _ _ ih jh | pair _ _ _ _ _ _ ih jh =>
    simp only [Expr.substTerm, Expr.substCube, ih h, jh h]
  | fst _ _ _ _ ih => simp only [Expr.substTerm, Expr.substCube, ih h]
  | snd _ _ _ _ _ ih => simp only [Expr.substTerm, Expr.substCube, ih h]

private theorem fits_constant (src : Telescope H Γ)
    (h : OrdinaryImages.Fits H hints Ξ Γ Δ t) (θ : CubeSubst Ω Ξ) :
    ConstantImages t θ Γ.length := by
  have ordinary : ∀ ⦃j : ℕ⦄, j < Γ.length → ∃ B, Γ[j]? = some (.id, B) := by
    clear h
    induction src with
    | nil => simp
    | extend _ _ ih =>
      intro j hj
      cases j with
      | zero => exact ⟨_, rfl⟩
      | succ j => exact ih (Nat.lt_of_succ_lt_succ hj)
  intro i e
  obtain ⟨B, hit⟩ := ordinary e
  have same : ConstantImages Expr.var θ Δ.length := fun _ _ => rfl
  simpa only [Expr.substTerm_id] using term_subst_constant (h hit).1 θ same

private theorem boundary_of_run {δ : Context} {F : Tel μ} {a : Expr}
    {Y : RealizedTable μ μ F.1} {v : Section (ordinalSplit μ) Y}
    (h : Terms.run H large hints δ.types F a = some ⟨Y, v⟩) :
    Restricted.boundary H large hints (atlas μ) δ F Y a = some v := by
  have b := Horizontal.branch_ok (ctx := δ) h
  cases a <;> try exact b
  case recOr => cases h

/-- Interpret an ordinary prescription at the actual named face after
term and cube substitution. The ordinary map comes from the component
judgments. Its composite with the cartesian shape change induces the
same computed restriction and explicit forgetting in both orders. -/
theorem mixed (θ : CubeSubst Ξ γ.cubes)
    (src : Telescope H γ.types) (dst : Telescope H Δ)
    (scope : γ.topes.all (Tope.checkScope γ.cubes) = true)
    (guard : φ.checkScope γ.cubes = true)
    (form : Form H γ.types A l)
    (term : Terms.Typing H hints (γ.withFace φ).cubes (γ.withFace φ).types x A)
    (fits : OrdinaryImages.Fits H hints γ.cubes γ.types Δ t)
    (labels : Terms.Aligned hints hints γ.cubes γ.types Δ t x) :
    let δ := (γ.retype Δ).substCube θ
    let R := Expr.restrict A φ x
    let A' := (A.substCube θ).substTerm Ξ (t.reindexCube θ)
    let x' := (x.substCube θ).substTerm Ξ (t.reindexCube θ)
    let target := (Modality.id, Expr.restrict A' (φ.subst θ) x') :: δ.types
    CheckedTermSubst L ((γ.substCube θ).withTerm (R.substCube θ)) target (t.reindexCube θ).lift ∧
    ∃ (G F W : Tel μ) (τ : F.1 ⟶ G.1) (σ : W.1 ⟶ F.1) (o : Output G)
      (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
      (f : telescope H large (base γ.cubes γ.topes) Δ = some F)
      (w : telescope H large (base Ξ (γ.topes.subst θ)) δ.types = some W),
      τ ≫ dropTo G (root e).1 = dropTo F (root f).1 ∧
      Terms.Images H large hints G F Δ t τ ∧
      IsPullback σ (dropTo W (root w).1) (dropTo F (root f).1) (realizeMap (cube θ scope)) ∧
      (∃ (c : Cut (atlas μ) γ G φ) (d : Cut (atlas μ) δ W (φ.subst θ))
        (j : d.F.1 ⟶ c.F.1),
        faces H large γ G φ = some c ∧ faces H large δ W (φ.subst θ) = some d ∧
        IsPullback j d.i c.i (σ ≫ τ)) ∧
      build H large hints (faces H large) base γ G A φ x = some o ∧
      build H large hints (faces H large) base δ W ((A.substTerm γ.cubes t).substCube θ)
        (φ.subst θ) ((x.substTerm γ.cubes t).substCube θ) = some (o.reindex (σ ≫ τ)) ∧
      build H large hints (faces H large) base δ W A' (φ.subst θ) x' = some (o.reindex (σ ≫ τ)) ∧
      let o' := o.reindex (F := W) (σ ≫ τ)
      let k := ((ordinalComprehension μ).square (σ ≫ τ) o.restricted).map
      IsPullback k o'.restricted.display.proj o.restricted.display.proj (σ ≫ τ) ∧
      Slots L H target (push W o'.restricted) ∧
      Terms.Images H large hints (push G o.restricted) (push W o'.restricted) target
        (t.reindexCube θ).lift k ∧
      ∀ {D : BisimplicialSet.{0}} (g : D ⟶ (push W o'.restricted).1),
        o'.testForget g ≫ ((ordinalComprehension μ).square (σ ≫ τ) o.ambient).map =
          o.testForget (g ≫ k) := by
  let δ := (γ.retype Δ).substCube θ
  let b := realizeMap (cube θ scope)
  obtain ⟨G, F, τ, p, q, e, f, proj, pr, overBase, moves, images⟩ :=
    fits.over (large := large) src dst (𝟙 (base γ.cubes γ.topes))
  obtain ⟨_, rfl⟩ := projects proj
  obtain ⟨_, rfl⟩ := projects pr
  rw [Category.comp_id] at overBase
  obtain ⟨F', W, σ, p, q, ff, ww, pp, qq, shape, renames, change⟩ := dst.cartesian (hμ := large) b
  have same := Option.some.inj (ff.symm.trans f)
  subst F'
  obtain ⟨_, rfl⟩ := projects pp
  obtain ⟨_, rfl⟩ := projects qq
  have fixed : δ.types = Δ := constantTypes (γ := γ.retype Δ) dst θ
  have dst' : Telescope H δ.types := fixed ▸ dst
  have w : telescope H large (base Ξ (γ.topes.subst θ)) δ.types = some W := fixed ▸ ww
  have r := Shapes.restriction (large := large) src scope guard form (.term term)
  obtain ⟨raw, c, X, v, _, hit, ambient, _, source, faceSrc, faceAmbient, faceRead, _⟩ := r.compute e
  obtain ⟨d, next, faceDst, _⟩ := placed (γ := δ) (φ := φ.subst θ) dst' w
  have go : (σ ≫ τ) ≫ dropTo G (root e).1 = dropTo W (root w).1 ≫ b := by
    rw [Category.assoc, overBase]
    exact shape.w
  have first := Option.some.inj (c.source.symm.trans (selected (G := G) (γ := γ) (root e).1))
  have last := Option.some.inj (d.source.symm.trans (selected (G := W) (γ := δ) (root w).1))
  have rows : LocalBranches.CubeRows θ (c.points.pull (σ ≫ τ)) d.points := by
    rw [first, last, show ((points γ).pull (dropTo G (root e).1)).pull (σ ≫ τ) =
      (points γ).pull (dropTo W (root w).1 ≫ b) from congrArg (points γ).pull go]
    exact fun _ _ _ => rfl
  obtain ⟨j, cut⟩ := Nested.cubeSquare (c := c) (d := d) guard rows
  have step : Moves H γ.types Δ G W t (σ ≫ τ) := by
    have m := Tests.compose large γ.cubes moves change
    have same : Tests.thenSub γ.cubes t Expr.var = t := funext fun i => Expr.substTerm_id (t i) γ.cubes
    rw [same] at m
    exact m
  have img : Terms.Images H large hints G W Δ t (σ ≫ τ) := by
    have renameId (a : Expr) : a.renameTerm id = a := by
      rw [← Expr.substTerm_id (a.renameTerm id) γ.cubes, Expr.substTerm_renameTerm]
      exact Expr.substTerm_id a γ.cubes
    simpa only [renameId] using Tests.imagesRename images renames (fun _ _ h => h)
  have step' : Moves H γ.types δ.types G W t (σ ≫ τ) := fixed ▸ step
  have img' : Terms.Images H large hints G W δ.types t (σ ≫ τ) := fixed ▸ img
  obtain ⟨U, u, dep, s, vars⟩ := src.compute (hμ := large) (base γ.cubes (φ :: γ.topes))
  have same := Option.some.inj (u.symm.trans faceSrc)
  subst U
  obtain ⟨V, z, _, s', _⟩ := dst'.compute (hμ := large) (base δ.cubes ((φ.subst θ) :: δ.topes))
  have same := Option.some.inj (z.symm.trans faceDst)
  subst V
  obtain ⟨_, computed⟩ := term.compute s vars
  obtain ⟨v', run⟩ := computed.atType faceAmbient
  have same := Option.some.inj ((boundary_of_run (δ := γ.withFace φ) run).symm.trans faceRead)
  subst v'
  obtain ⟨U, u, depth, _, _⟩ := src.compute (hμ := large) (base γ.cubes γ.topes)
  have same := Option.some.inj (u.symm.trans e)
  subst U
  have moved := term.action vars (Cut.moves large cut step' s s')
    (Cut.images cut (dep.trans depth.symm) img') (fixed ▸ labels) run
  have pulled : Terms.run H large hints δ.types d.F (x.substTerm γ.cubes t) =
      some ⟨(X.reindex (σ ≫ τ)).reindex d.i, c.value (X := X) (v := v) cut⟩ :=
    moved.trans (congrArg some (c.value_pack (X := X) (v := v) cut))
  let o := c.output X v
  have const := fits_constant src fits θ
  have aeq := form_subst_constant form θ const
  have xeq : (x.substTerm γ.cubes t).substCube θ = x.substTerm γ.cubes t :=
    term_subst_constant term θ const
  have targetBuild : build H large hints (faces H large) base δ W (A.substTerm γ.cubes t)
      (φ.subst θ) (x.substTerm γ.cubes t) = some (o.reindex (σ ≫ τ)) := by
    rw [c.output_reindex (d := d) cut]
    exact built next (form.natural (Ξ := γ.cubes) step' ambient) faceDst
      (boundary_of_run (δ := δ.withFace (φ.subst θ)) pulled)
  have typed := fits.checked src (dst.checked (ctx := γ.retype Δ) rfl scope)
  have sc : (Expr.restrict A φ x).checkScope γ.cubes γ.types.length = true := by
    have xsc : x.checkScope γ.cubes γ.types.length = true := term.scope
    simp only [Expr.checkScope, form.scope, guard, xsc, Bool.and_self]
  have imgCube : Terms.Images H large hints G W δ.types (t.reindexCube θ) (σ ≫ τ) := by
    intro i z slotHit E Θ ρ ψ slots rn codes
    have bounded : i < γ.types.length := by
      have present : (slot G i).isSome = true := by rw [slotHit]; rfl
      rw [LocalBranches.slot_isSome, depth] at present
      exact of_decide_eq_true present
    change Terms.run H large hints Θ E (((t i).substCube θ).renameTerm ρ) = _
    rw [const bounded]
    exact img' slotHit slots rn codes
  refine ⟨typed.liftTerm_substCube (raw.substTerm typed) sc θ,
    G, F, W, τ, σ, o, e, f, w, overBase, images, shape, ⟨c, d, j, hit, next, cut⟩,
    source, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aeq, xeq]
    exact targetBuild
  · rw [← Expr.substTerm_substCube, ← Expr.substTerm_substCube, aeq, xeq]
    exact targetBuild
  · exact o.restricted.display_reindex (σ ≫ τ)
  · intro i k eq
    cases i with
    | zero => cases eq
    | succ i =>
      obtain ⟨a⟩ := step'.dst (k := i) eq
      exact ⟨a.weaken _⟩
  · exact imgCube.lift o.restricted _
  · exact o.testForget_reindex (σ ≫ τ)

end
end RzkBridge.Direct.CubePrescription
