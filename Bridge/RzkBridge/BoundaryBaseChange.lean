import RzkBridge.HorizontalRestriction

/-!
# Cartesian base change of a typed restriction

Pull back both the face and the display. The ambient square determines
the prescribed value on the new face. Agreement then reflects and
descends along the two squares, giving a cartesian comparison of the
constrained totals.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.TypedBoundary

universe u v

variable {S S' Γ Δ E E' T : BisimplicialSet.{u}} {j : S ⟶ Γ} {j' : S' ⟶ Δ}
    {q : E ⟶ Γ} {q' : E' ⟶ Δ} {k : S' ⟶ S} {e : E' ⟶ E} {σ : Δ ⟶ Γ}
    (a : TypedBoundary j q) (face : IsPullback k j' j σ) (ambient : IsPullback e q' q σ)

/-- The value is pulled back at the specified family. -/
noncomputable def pull (a : TypedBoundary j q) (face : IsPullback k j' j σ)
    (ambient : IsPullback e q' q σ) : TypedBoundary j' q' where
  val := ambient.lift (k ≫ a.val) j' (by rw [Category.assoc, a.over, face.w])
  over := ambient.lift_snd _ _ _

theorem pull_val : (a.pull face ambient).val ≫ e = k ≫ a.val :=
  ambient.lift_fst _ _ _

/-- The new test and its composite with σ check the same boundary condition. -/
theorem pull_agrees_iff {τ : T ⟶ Δ} (z : Over q' τ) :
    (a.pull face ambient).Agrees z ↔
      a.Agrees (σ := τ ≫ σ) ⟨z.val ≫ e, by rw [Category.assoc, ambient.w,
        ← Category.assoc, z.property]⟩ := by
  constructor
  · intro h D i x w
    let y := face.lift x (i ≫ τ) (by rw [Category.assoc, w])
    have yj : y ≫ j' = i ≫ τ := face.lift_snd _ _ _
    have yk : y ≫ k = x := face.lift_fst _ _ _
    change i ≫ z.val ≫ e = x ≫ a.val
    rw [← Category.assoc, h i y yj.symm, Category.assoc, a.pull_val, ← Category.assoc, yk]
  · intro h D i y w
    apply ambient.hom_ext
    · rw [Category.assoc, Category.assoc, a.pull_val, ← Category.assoc y]
      exact h i (y ≫ k) (by rw [← Category.assoc, w, Category.assoc, ← face.w, Category.assoc])
    · rw [Category.assoc, z.property, Category.assoc, (a.pull face ambient).over, w]

variable [Mono j]

/-- The comparison is forced to preserve the prescription, even when
one asks only for a map commuting with the two forgetful maps. -/
theorem value_of_comparison (face : IsPullback k j' j σ) (ambient : IsPullback e q' q σ)
    (b : TypedBoundary j' q') (d : b.total ⟶ a.total)
    (hd : d ≫ a.forget = b.forget ≫ e) : b.val ≫ e = k ≫ a.val := by
  have := face.mono_snd_of_mono
  have w : (b.boundary ≫ d) ≫ a.proj = k ≫ j := by
    change (b.boundary ≫ d) ≫ a.forget ≫ q = _
    rw [Category.assoc, ← Category.assoc d, hd, Category.assoc, ambient.w,
      ← Category.assoc b.forget, ← Category.assoc, b.cartesian.w, Category.id_comp, face.w]
  rw [← b.boundary_forget, Category.assoc, ← hd, ← Category.assoc,
    a.compute _ _ w, Category.assoc, a.boundary_forget]

private theorem factored_agrees (z : T ⟶ E) (f : T ⟶ a.total)
    (h : f ≫ a.forget = z) : a.Agrees (σ := z ≫ q) ⟨z, rfl⟩ := by
  subst z
  intro D i x w
  have eq : (i ≫ f) ≫ a.proj = x ≫ j := by
    change (i ≫ f) ≫ a.forget ≫ q = _
    rw [Category.assoc] at w
    rw [Category.assoc, w]
  change i ≫ f ≫ a.forget = x ≫ a.val
  rw [← Category.assoc, a.compute _ _ eq, Category.assoc, a.boundary_forget]

private noncomputable def toOld (a : TypedBoundary j q) (face : IsPullback k j' j σ)
    (ambient : IsPullback e q' q σ) :
    {d : (a.pull face ambient).total ⟶ a.total //
      d ≫ a.forget = (a.pull face ambient).forget ≫ e} := by
  have := face.mono_snd_of_mono
  let b := a.pull face ambient
  let z : Over q' b.proj := ⟨b.forget, rfl⟩
  have h : b.Agrees z := b.factored_agrees b.forget (𝟙 _) (Category.id_comp _)
  let s := (a.sections (b.proj ≫ σ))
  let t : {t : Over q (b.proj ≫ σ) // a.Agrees t} :=
    ⟨_, (a.pull_agrees_iff face ambient z).mp h⟩
  exact ⟨(s.symm t).val, congrArg (fun u => u.val.val) (s.apply_symm_apply t)⟩

noncomputable def pullMap (a : TypedBoundary j q) (face : IsPullback k j' j σ)
    (ambient : IsPullback e q' q σ) : (a.pull face ambient).total ⟶ a.total :=
  (a.toOld face ambient).val

theorem pullMap_forget :
    a.pullMap face ambient ≫ a.forget = (a.pull face ambient).forget ≫ e :=
  (a.toOld face ambient).property

private theorem factor (f : T ⟶ a.total) (z : T ⟶ E') (w : f ≫ a.forget = z ≫ e) :
    ∃ u : T ⟶ (a.pull face ambient).total, u ≫ (a.pull face ambient).forget = z := by
  have := face.mono_snd_of_mono
  let b := a.pull face ambient
  let t : Over q' (z ≫ q') := ⟨z, rfl⟩
  have ht : b.Agrees t := by
    apply (a.pull_agrees_iff face ambient t).mpr
    intro D i x h
    apply a.factored_agrees (z ≫ e) f w i x
    rw [Category.assoc z, ambient.w, ← Category.assoc z, h]
  let s := b.sections (z ≫ q')
  exact ⟨(s.symm ⟨t, ht⟩).val, congrArg (fun u => u.val.val) (s.apply_symm_apply ⟨t, ht⟩)⟩

theorem pull_forget_cartesian :
    IsPullback (a.pullMap face ambient) (a.pull face ambient).forget a.forget e := by
  apply IsPullback.of_isLimit' ⟨a.pullMap_forget face ambient⟩
  refine PullbackCone.IsLimit.mk _
    (fun s => (a.factor face ambient s.fst s.snd s.condition).choose) ?_ ?_ ?_
  · intro s
    apply (cancel_mono a.forget).mp
    rw [Category.assoc, a.pullMap_forget, ← Category.assoc,
      (a.factor face ambient s.fst s.snd s.condition).choose_spec, s.condition]
  · exact fun s => (a.factor face ambient s.fst s.snd s.condition).choose_spec
  · intro s u _ h
    apply (cancel_mono (a.pull face ambient).forget).mp
    exact h.trans (a.factor face ambient s.fst s.snd s.condition).choose_spec.symm

theorem pull_cartesian :
    IsPullback (a.pullMap face ambient) (a.pull face ambient).proj a.proj σ :=
  (a.pull_forget_cartesian face ambient).paste_vert ambient

theorem pull_boundary [Mono j'] :
    (a.pull face ambient).boundary ≫ a.pullMap face ambient = k ≫ a.boundary := by
  apply (cancel_mono a.forget).mp
  rw [Category.assoc, a.pullMap_forget, ← Category.assoc, boundary_forget,
    a.pull_val, Category.assoc, boundary_forget]

/-- The cartesian comparison uses the actual restriction at the lifted
value. The old relative fibration and the same strict bound pull back. -/
noncomputable def horizontalBaseChange (a : TypedBoundary j q) (face : IsPullback k j' j σ)
    (ambient : IsPullback e q' q σ) {U K : SSet.{u}} {i : U ⟶ K} [Mono i]
    {s : S ⟶ verticallyDiscrete.obj U} {g : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback s j (verticallyDiscrete.map i) g)
    {κ : Cardinal.{v}} (hq : IsReedyFibration q) (small : HasSmallFibers q κ) :
    CartesianDisplay (a.horizontalDisplay h hq small) σ := by
  have := mono_horizontal h
  exact (a.horizontalDisplay h hq small).baseChange (a.pull_cartesian face ambient)

end RzkBridge.TypedBoundary
