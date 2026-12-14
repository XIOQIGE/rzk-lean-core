import RzkBridge.BoundaryBaseChange

/-!
# Weakening of typed boundaries

An inclusion of faces that preserves their prescribed values induces a map
between the restricted totals over the ambient display. These maps compose
and commute with cartesian change of base.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.TypedBoundary

universe u

variable {Γ E S₁ S₂ S₃ T U : BisimplicialSet.{u}}
    {q : E ⟶ Γ} {j₁ : S₁ ⟶ Γ} {j₂ : S₂ ⟶ Γ} {j₃ : S₃ ⟶ Γ}

/-- A weakening preserves the prescription along the inclusion of its weaker face. -/
structure Weakening (a : TypedBoundary j₁ q) (b : TypedBoundary j₂ q) where
  face : S₂ ⟶ S₁
  over : face ≫ j₁ = j₂
  value : face ≫ a.val = b.val

namespace Weakening

variable {a : TypedBoundary j₁ q} {b : TypedBoundary j₂ q} {c : TypedBoundary j₃ q}
    (w : Weakening a b)

theorem agrees (w : Weakening a b) {τ : T ⟶ Γ} {z : Over q τ} (h : a.Agrees z) : b.Agrees z := by
  intro D i x eq
  calc
    i ≫ z.val = (x ≫ w.face) ≫ a.val :=
      h i (x ≫ w.face) (by rw [Category.assoc, w.over, eq])
    _ = x ≫ b.val := by rw [Category.assoc, w.value]

/-- The face maps compose in the order opposite to the maps of restricted totals. -/
def comp (v : Weakening b c) : Weakening a c where
  face := v.face ≫ w.face
  over := by rw [Category.assoc, w.over, v.over]
  value := by rw [Category.assoc, w.value, v.value]

variable [Mono j₁] [Mono j₂]

/-- The canonical map of restricted totals lifts the ambient map of the stronger boundary. -/
noncomputable def hom : a.total ⟶ b.total :=
  ((b.sections a.proj).symm
    ⟨a.underlying ⟨𝟙 a.total, Category.id_comp _⟩,
      w.agrees (a.underlying_agrees ⟨𝟙 a.total, Category.id_comp _⟩)⟩).val

@[reassoc]
theorem hom_forget : w.hom ≫ b.forget = a.forget := by
  rw [hom, ← b.sections_val, Equiv.apply_symm_apply]
  exact Category.id_comp _

@[reassoc]
theorem hom_proj : w.hom ≫ b.proj = a.proj := by
  rw [proj, ← Category.assoc, w.hom_forget]

/-- Every map of these totals over the ambient display is the canonical weakening. -/
theorem hom_unique (f : a.total ⟶ b.total) (hf : f ≫ b.forget = a.forget) : f = w.hom :=
  (cancel_mono b.forget).mp (hf.trans w.hom_forget.symm)

@[reassoc]
theorem face_hom : w.face ≫ a.boundary ≫ w.hom = b.boundary := by
  apply (cancel_mono b.forget).mp
  rw [b.boundary_forget, Category.assoc, Category.assoc, w.hom_forget, a.boundary_forget, w.value]

/-- Weaken a generalized section over any test map into the base. -/
noncomputable def mapSection {τ : T ⟶ Γ} (z : Over a.proj τ) : Over b.proj τ :=
  ⟨z.val ≫ w.hom, by rw [Category.assoc, w.hom_proj, z.property]⟩

theorem sections_mapSection {τ : T ⟶ Γ} (z : Over a.proj τ) :
    b.sections τ (w.mapSection z) = ⟨(a.sections τ z).val, w.agrees (a.sections τ z).property⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [b.sections_val, a.sections_val]
  change (z.val ≫ w.hom) ≫ b.forget = z.val ≫ a.forget
  rw [Category.assoc, w.hom_forget]

theorem mapSection_precompose {τ : T ⟶ Γ} (z : Over a.proj τ) (f : U ⟶ T) :
    w.mapSection (precompose z f) = precompose (w.mapSection z) f := by
  apply (b.sections (f ≫ τ)).injective
  apply Subtype.ext
  rw [w.sections_mapSection, b.sections_precompose, w.sections_mapSection, a.sections_precompose]

variable [Mono j₃]

theorem hom_comp (v : Weakening b c) : (w.comp v).hom = w.hom ≫ v.hom := by
  symm
  apply (w.comp v).hom_unique
  rw [Category.assoc, v.hom_forget, w.hom_forget]

section BaseChange

variable {Δ E' S₁' S₂' : BisimplicialSet.{u}} {σ : Δ ⟶ Γ} {q' : E' ⟶ Δ}
    {j₁' : S₁' ⟶ Δ} {j₂' : S₂' ⟶ Δ} {k₁ : S₁' ⟶ S₁} {k₂ : S₂' ⟶ S₂} {e : E' ⟶ E}
    (face₁ : IsPullback k₁ j₁' j₁ σ) (face₂ : IsPullback k₂ j₂' j₂ σ)
    (ambient : IsPullback e q' q σ)

omit [Mono j₁] [Mono j₂] in
/-- The pulled face inclusion preserves the lifted values in the same pulled display. -/
noncomputable def pull : Weakening (a.pull face₁ ambient) (b.pull face₂ ambient) where
  face := face₁.lift (k₂ ≫ w.face) j₂' (by rw [Category.assoc, w.over, face₂.w])
  over := face₁.lift_snd _ _ _
  value := by
    apply ambient.hom_ext
    · rw [Category.assoc, a.pull_val, b.pull_val, ← Category.assoc,
        face₁.lift_fst, Category.assoc, w.value]
    · rw [Category.assoc, (a.pull face₁ ambient).over, face₁.lift_snd, (b.pull face₂ ambient).over]

omit [Mono j₁] [Mono j₂] in
/-- Agreement weakens after either pulling the prescriptions or testing in the original display. -/
theorem pull_agrees (w : Weakening a b) {τ : T ⟶ Δ} {z : Over q' τ}
    (h : (a.pull face₁ ambient).Agrees z) : (b.pull face₂ ambient).Agrees z :=
  (b.pull_agrees_iff face₂ ambient z).mpr (w.agrees ((a.pull_agrees_iff face₁ ambient z).mp h))

/-- The weakening of the pulled boundaries is the cartesian lift of the original
weakening with the pulled source's forgetful map to the pulled display. -/
theorem hom_pull_eq_lift :
    letI := face₁.mono_snd_of_mono
    letI := face₂.mono_snd_of_mono
    (w.pull face₁ face₂ ambient).hom =
      (b.pull_forget_cartesian face₂ ambient).lift (a.pullMap face₁ ambient ≫ w.hom)
        (a.pull face₁ ambient).forget
        (by rw [Category.assoc, w.hom_forget, a.pullMap_forget]) := by
  apply (cancel_mono (b.pull face₂ ambient).forget).mp
  rw [hom_forget, IsPullback.lift_snd]

/-- Weakening and change of base commute on the actual restricted totals. -/
theorem hom_pull :
    letI := face₁.mono_snd_of_mono
    letI := face₂.mono_snd_of_mono
    (w.pull face₁ face₂ ambient).hom ≫ b.pullMap face₂ ambient =
      a.pullMap face₁ ambient ≫ w.hom := by
  rw [w.hom_pull_eq_lift face₁ face₂ ambient, IsPullback.lift_fst]

end BaseChange

end Weakening

end RzkBridge.TypedBoundary
