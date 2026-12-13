import RzkBridge.LowerCoherence
import RzkBridge.ReedyClosure

/-!
# Dependent sums of selected ordinal tables

A fresh enumeration of a composite display's whole fiber could depend
on its base. Enumerate pairs of local labels instead. Under substitution
these pairs retain exactly the same type and the same enumeration.
-/

open CategoryTheory Cardinal LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.RealizedTable

universe u

variable {μ κ : Cardinal.{u}} {Γ X : BisimplicialSet.{u}}
    (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)

private def labels {m n : Degree} (x : (Γ.obj m).obj n) : Type u :=
  Σ i : Set.Iio (A.val.cut x), Set.Iio (B.val.cut ⟨x, i⟩)

private noncomputable def pairEquiv {m n : Degree} (x : (Γ.obj m).obj n) :
    A.labels B x ≃ Fiber (B.display.proj ≫ A.display.proj) x where
  toFun z := ⟨⟨⟨x, z.1⟩, z.2⟩, rfl⟩
  invFun := by
    rintro ⟨⟨⟨y, i⟩, j⟩, h⟩
    change y = x at h
    subst y
    exact ⟨i, j⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨y, i⟩, j⟩, h⟩
    change y = x at h
    subst y
    rfl

-- The choice depends only on the type of pairs and the ambient ordinal.
private noncomputable def enumerate (T : Type u) (h : Cardinal.mk T < μ) :
    OrdinalChart μ μ T :=
  OrdinalChart.ofEquiv le_rfl h
    (Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk T))))

noncomputable def sigmaCharts (reg : μ.IsRegular) :
    OrdinalCharts μ μ (B.display.proj ≫ A.display.proj) where
  chart x :=
    (enumerate (A.labels B x) (by
      rw [Cardinal.mk_congr (A.pairEquiv B x)]
      exact Cardinal.lift_lt.mp (A.display.sigma_small B.display x reg))).comap
        (A.pairEquiv B x).symm

noncomputable def sigma (reg : μ.IsRegular) : RealizedTable μ μ Γ :=
  ofCharts (A.display.sigma B.display reg) (A.sigmaCharts B reg)

/-- The actual two-stage total maps isomorphically to the selected total. -/
noncomputable def sigmaComparison (reg : μ.IsRegular) :
    B.display.total ⟶ (A.sigma B reg).display.total :=
  (A.sigmaCharts B reg).comparison

theorem sigmaComparison_isIso (reg : μ.IsRegular) : IsIso (A.sigmaComparison B reg) :=
  (A.sigmaCharts B reg).comparison_isIso

theorem sigmaComparison_pullback (reg : μ.IsRegular) :
    IsPullback (A.sigmaComparison B reg) (B.display.proj ≫ A.display.proj)
      (A.sigma B reg).display.proj (𝟙 Γ) :=
  (A.sigmaCharts B reg).comparison_isPullback

theorem sigma_small (reg : μ.IsRegular) (hκ : κ.IsRegular) (a : A.Small κ) (b : B.Small κ) :
    (A.sigma B reg).Small κ := by
  let D : SmallReedyDisplay Γ κ := ⟨_, A.display.proj, A.display.reedy, a⟩
  let E : SmallReedyDisplay D.total κ := ⟨_, B.display.proj, B.display.reedy, b⟩
  intro m n x
  have eq := Cardinal.mk_congr (fiberEquiv (A.sigmaComparison_pullback B reg) x)
  change Cardinal.mk (Fiber (B.display.proj ≫ A.display.proj) x) =
    Cardinal.mk (Fiber (A.sigma B reg).display.proj x) at eq
  rw [← eq]
  exact D.sigma_small E x hκ

theorem sigma_reindex (reg : μ.IsRegular) (f : X ⟶ Γ) :
    (A.sigma B reg).reindex f =
      (A.reindex f).sigma (B.reindex (A.property.regular.reindexMap f)) reg := by
  have h := (B.display_reindex (A.property.regular.reindexMap f)).paste_vert (A.display_reindex f)
  refine (ofCharts_reindex (A.display.sigma B.display reg) (A.sigmaCharts B reg) h).trans ?_
  apply Subtype.ext
  apply congrArg OrdinalCharts.table
  apply OrdinalCharts.ext
  funext m n x
  apply OrdinalChart.ext
  · rfl
  · apply Function.Embedding.ext
    rintro ⟨⟨⟨y, i⟩, j⟩, e⟩
    change y = x at e
    subst y
    rfl

end RzkBridge.RealizedTable

namespace RzkBridge.OrdinalHierarchy

universe u

/-- Both the ambient and all inner bounds of the finite standard sequence
are regular. No strong-limit assumption is used for dependent sums. -/
theorem bound_regular (n : ℕ) : (bound.{u} n).IsRegular := by
  induction n with
  | zero => exact isRegular_aleph0
  | succ n ih => exact isRegular_succ (ih.1.trans (cantor _).le)

variable {μ : Cardinal.{u}} {n : ℕ} (H : OrdinalHierarchy μ n) (i : Fin n)
    (reg : μ.IsRegular) (smallReg : (H.size i).IsRegular)
    {Γ X : BisimplicialSet.{u}} (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)
    (a : A.Small (H.size i)) (b : B.Small (H.size i))

/-- A section in the actual level-i universe for the selected dependent sum. -/
noncomputable def sigmaName (reg : μ.IsRegular) (smallReg : (H.size i).IsRegular)
    (a : A.Small (H.size i)) (b : B.Small (H.size i)) : H.Code Γ i :=
  H.name i (A.sigma B reg) (A.sigma_small B reg smallReg a b)

theorem decode_sigmaName :
    H.decode i (H.sigmaName i A B reg smallReg a b) = A.sigma B reg :=
  H.decode_name _ (A.sigma_small B reg smallReg a b)

theorem subst_sigmaName (f : X ⟶ Γ) :
    H.subst f (H.sigmaName i A B reg smallReg a b) =
      H.sigmaName i (A.reindex f) (B.reindex (A.property.regular.reindexMap f))
        reg smallReg (a.reindex f) (b.reindex _) := by
  apply H.decode_injective
  rw [H.decode_subst, H.decode_sigmaName, H.decode_sigmaName, A.sigma_reindex]

end RzkBridge.OrdinalHierarchy
