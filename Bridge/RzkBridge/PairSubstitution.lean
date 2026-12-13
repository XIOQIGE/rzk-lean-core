import Semantics.DependentTypes

namespace Semantics.Comprehension

/-- The arrow of a dependent pair commutes with the two successive display comparisons. -/
theorem pairSections_map {M : SplitComprehensionCat} (P : Comprehension M) {Γ Δ : M.Ctx}
    (σ : M.Subst Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (ab : PairSections A B) :
    M.compSubst (P.square (P.square σ A).map B).map
      (P.pair (ab.reindex P σ).1.val (M.reindexTy (P.square σ A).map B)
        (ab.reindex P σ).2).val = M.compSubst (P.pair ab.1.val B ab.2).val σ :=
  (P.pair_square (P.pair_reindex σ ab.1).symm B rfl ab.2).symm

/-- Compare sections by their arrows into the unreindexed total space. -/
theorem reindex_of_map {M : SplitComprehensionCat} (P : Comprehension M) {Γ Δ : M.Ctx}
    (σ : M.Subst Δ Γ) {S : M.Ty Γ} {T : M.Ty Δ} (h : M.reindexTy σ S = T)
    (a : Section M S) (b : Section M T)
    (e : M.compSubst (changeSource h (P.square σ S).map) b.val = M.compSubst a.val σ) :
    (P.reindex σ a).transport h = b := by
  subst T
  refine Eq.trans ?_ (P.unpair_pair σ S b)
  exact congrArg (P.unpair σ S) (Subtype.ext e.symm)

end Semantics.Comprehension
