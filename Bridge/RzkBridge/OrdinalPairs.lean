import RzkBridge.OrdinalSigma
import RzkBridge.PairSubstitution

/-!
# Terms of selected dependent sums

Use the comparison with the iterated total space to encode and recover
pairs of sections. Its naturality must relate maps, even after the chosen
presentations of the two reindexed sums have been identified.
-/

open CategoryTheory LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge

universe u

variable {μ : Cardinal.{u}} {Γ X : BisimplicialSet.{u}}

namespace RealizedTable

private theorem map_cell (T : RealizedTable μ μ Γ) (f : X ⟶ Γ)
    {S : RealizedTable μ μ X} (h : T.reindex f = S) {m n : Degree}
    (z : (S.display.total.obj m).obj n) :
    let g : S.display.total ⟶ T.display.total :=
      changeSource (M := ordinalSplit μ) h (T.property.regular.reindexMap f)
    ((g.app m).app n z).1 = (f.app m).app n z.1 ∧
      ((g.app m).app n z).2.1 = z.2.1 := by
  subst S
  exact ⟨rfl, rfl⟩

variable (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)
    (reg : μ.IsRegular)

theorem sigmaComparison_reindex (f : X ⟶ Γ) :
    (A.reindex f).sigmaComparison (B.reindex (A.property.regular.reindexMap f)) reg ≫
      changeSource (M := ordinalSplit μ) (A.sigma_reindex B reg f)
        ((A.sigma B reg).property.regular.reindexMap f) =
    B.property.regular.reindexMap (A.property.regular.reindexMap f) ≫
      A.sigmaComparison B reg := by
  ext m n z
  rcases z with ⟨⟨x, i⟩, j⟩
  have h := map_cell (A.sigma B reg) f (A.sigma_reindex B reg f)
    ((((A.reindex f).sigmaComparison (B.reindex (A.property.regular.reindexMap f))
      reg).app m).app n ⟨⟨x, i⟩, j⟩)
  exact OrdinalTable.cell_ext (T := (A.sigma B reg).val) h.1 h.2

private noncomputable def selectedSections :
    SmallReedyDisplay.Over (B.display.proj ≫ A.display.proj) (𝟙 Γ) ≃
      Section (ordinalSplit μ) (A.sigma B reg) := by
  letI := A.sigmaComparison_isIso B reg
  let e := asIso (A.sigmaComparison B reg)
  have h : e.hom ≫ (A.sigma B reg).display.proj = B.display.proj ≫ A.display.proj :=
    (A.sigmaComparison_pullback B reg).w.trans (Category.comp_id _)
  refine ⟨fun z => ⟨z.val ≫ e.hom, ?_⟩, fun z => ⟨z.val ≫ e.inv, ?_⟩, ?_, ?_⟩
  · change (z.val ≫ e.hom) ≫ (A.sigma B reg).display.proj = 𝟙 Γ
    rw [Category.assoc, h, z.property]
  · rw [Category.assoc, ← h, e.inv_hom_id_assoc]
    exact z.property
  · intro z
    apply Subtype.ext
    change (z.val ≫ e.hom) ≫ e.inv = z.val
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro z
    apply Subtype.ext
    change (z.val ≫ e.inv) ≫ e.hom = z.val
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]

noncomputable def sigmaSections :
    PairSections (M := ordinalSplit μ) A B ≃ Section (ordinalSplit μ) (A.sigma B reg) :=
  let P := ordinalComprehension μ
  let over : PairSections (M := ordinalSplit μ) A B ≃
      Σ a : Section (ordinalSplit μ) A, ArrowOver (ordinalSplit μ) a.val B :=
    Equiv.sigmaCongrRight fun a =>
      ⟨P.pair a.val B, P.unpair a.val B, P.unpair_pair _ _, P.pair_unpair _ _⟩
  over.trans ((SmallReedyDisplay.sigmaSections A.display.proj B.display.proj (𝟙 Γ)).symm.trans
    (A.selectedSections B reg))

theorem sigmaSections_reindex (f : X ⟶ Γ) (ab : PairSections (M := ordinalSplit μ) A B) :
    ((ordinalComprehension μ).reindex f (A.sigmaSections B reg ab)).transport
      (A.sigma_reindex B reg f) =
    (A.reindex f).sigmaSections (B.reindex (A.property.regular.reindexMap f)) reg
      (ab.reindex (ordinalComprehension μ) f) := by
  apply (ordinalComprehension μ).reindex_of_map
  let P := ordinalComprehension μ
  let g := A.property.regular.reindexMap f
  let cd := ab.reindex P f
  change ((P.pair cd.1.val (B.reindex g) cd.2).val ≫
    (A.reindex f).sigmaComparison (B.reindex g) reg) ≫
      changeSource (M := ordinalSplit μ) (A.sigma_reindex B reg f)
        ((A.sigma B reg).property.regular.reindexMap f) =
    f ≫ (P.pair ab.1.val B ab.2).val ≫ A.sigmaComparison B reg
  rw [Category.assoc, A.sigmaComparison_reindex, ← Category.assoc f]
  erw [← Category.assoc]
  exact congrArg (fun k : X ⟶ B.display.total => k ≫ A.sigmaComparison B reg)
    (P.pairSections_map f ab)

end RealizedTable

/-- Dependent sums in the split model, with both section operations
computed via the comparison isomorphism over the base. -/
noncomputable def ordinalDependentSums (reg : μ.IsRegular) :
    DependentSums (ordinalComprehension μ) where
  form A B := RealizedTable.sigma A B reg
  pair {_} {A} {B} := RealizedTable.sigmaSections A B reg
  components {_} {A} {B} := (RealizedTable.sigmaSections A B reg).symm
  components_pair {_} {A} {B} := (RealizedTable.sigmaSections A B reg).symm_apply_apply
  pair_components {_} {A} {B} := (RealizedTable.sigmaSections A B reg).apply_symm_apply
  form_reindex f A B := RealizedTable.sigma_reindex A B reg f
  components_reindex {_} {_} f {A} {B} z := by
    let e := RealizedTable.sigmaSections A B reg
    refine (Equiv.symm_apply_eq _).mpr ?_
    have h := RealizedTable.sigmaSections_reindex A B reg f (e.symm z)
    rw [show RealizedTable.sigmaSections A B reg (e.symm z) = z from e.apply_symm_apply z] at h
    exact h

theorem OrdinalHierarchy.decode_pair_form {n : ℕ} (H : OrdinalHierarchy μ n) (i : Fin n)
    (reg : μ.IsRegular) (smallReg : (H.size i).IsRegular)
    (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)
    (a : A.Small (H.size i)) (b : B.Small (H.size i)) :
    H.decode i (H.sigmaName i A B reg smallReg a b) = (ordinalDependentSums reg).form A B :=
  H.decode_sigmaName i reg smallReg A B a b

end RzkBridge
