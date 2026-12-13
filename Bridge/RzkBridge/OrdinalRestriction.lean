import RzkBridge.BoundaryBaseChange
import RzkBridge.LowerCoherence
import RzkBridge.RangeChart

/-!
# Selected ordinal coordinates for a typed restriction

The restricted fiber embeds into the original labels. Only its image
in the fixed ordinal is used to choose new coordinates. The cartesian
square of restricted totals and its forgetful equation ensure that this
image stays the same under substitution.
-/

open CategoryTheory Cardinal LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {μ κ : Cardinal.{u}} {Γ Δ S S' : BisimplicialSet.{u}} {j : S ⟶ Γ}
    {j' : S' ⟶ Δ} {k : S' ⟶ S} {σ : Δ ⟶ Γ}

namespace RealizedTable

variable (A : RealizedTable μ μ Γ) (a : TypedBoundary j A.display.proj)

/-- Read the original ordinal label after forgetting the boundary constraint. -/
private noncomputable def oldLabel {m n : Degree} (x : (Γ.obj m).obj n) :
    Fiber a.proj x ↪ μ.ord.ToType :=
  let f : Fiber a.proj x ↪ Fiber A.display.proj x :=
    ⟨fun z => ⟨(a.forget.app m).app n z.val, z.property⟩,
      fun _ _ e => Subtype.ext (injective_of_mono ((a.forget.app m).app n)
        (congrArg Subtype.val e))⟩
  f.trans (A.charts.chart x).label

noncomputable def restrictionCharts : OrdinalCharts μ μ a.proj where
  chart x := OrdinalChart.ofRange (A.oldLabel a x) (Cardinal.lift_lt.mp (a.small A.display.small x))

variable (ha : IsReedyFibration a.proj)

/-- The hypothesis on the projection is supplied by
`TypedBoundary.horizontal_reedy` for all horizontal faces. -/
noncomputable def restriction (ha : IsReedyFibration a.proj) : RealizedTable μ μ Γ :=
  ofCharts ⟨_, a.proj, ha, a.small A.display.small⟩ (A.restrictionCharts a)

noncomputable def restrictionComparison (ha : IsReedyFibration a.proj) :
    a.total ⟶ (A.restriction a ha).display.total :=
  (A.restrictionCharts a).comparison

theorem restrictionComparison_isIso : IsIso (A.restrictionComparison a ha) :=
  (A.restrictionCharts a).comparison_isIso

theorem restriction_pullback :
    IsPullback (A.restrictionComparison a ha) a.proj (A.restriction a ha).display.proj (𝟙 Γ) :=
  (A.restrictionCharts a).comparison_isPullback

theorem restriction_small (small : A.Small κ) : (A.restriction a ha).Small κ := by
  intro m n x
  have eq := Cardinal.mk_congr (fiberEquiv (A.restriction_pullback a ha) x)
  change Cardinal.mk (Fiber a.proj x) = Cardinal.mk (Fiber (A.restriction a ha).display.proj x) at eq
  rw [← eq]
  exact a.small small x

variable [Mono j] (face : IsPullback k j' j σ)

private theorem oldLabel_pull {m n : Degree} (x : (Δ.obj m).obj n)
    (z : Fiber (a.pull face (A.display_reindex σ)).proj x) :
    A.oldLabel a ((σ.app m).app n x) (fiberEquiv (a.pull_cartesian face (A.display_reindex σ)) x z) =
    (A.reindex σ).oldLabel (a.pull face (A.display_reindex σ)) x z := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (a.pullMap_forget face (A.display_reindex σ)) m) n) z.val
  exact congrArg (fun v : (A.display.total.obj m).obj n => v.2.1) h

theorem restrictionCharts_reindex :
    (A.restrictionCharts a).restrict (a.pull_cartesian face (A.display_reindex σ)) =
      (A.reindex σ).restrictionCharts (a.pull face (A.display_reindex σ)) := by
  apply OrdinalCharts.ext
  funext m n x
  exact OrdinalChart.ofRange_comap _
    (Cardinal.lift_lt.mp (a.small A.display.small ((σ.app m).app n x))) _ _
    (Cardinal.lift_lt.mp ((a.pull face (A.display_reindex σ)).small
      (A.reindex σ).display.small x)) (A.oldLabel_pull a face x)

theorem restriction_reindex (face : IsPullback k j' j σ)
    (hb : IsReedyFibration (a.pull face (A.display_reindex σ)).proj) :
    (A.restriction a ha).reindex σ =
      (A.reindex σ).restriction (a.pull face (A.display_reindex σ)) hb := by
  refine (ofCharts_reindex ⟨_, a.proj, ha, a.small A.display.small⟩ (A.restrictionCharts a)
    (a.pull_cartesian face (A.display_reindex σ))).trans ?_
  exact Subtype.ext (congrArg OrdinalCharts.table (A.restrictionCharts_reindex a face))

end RealizedTable

namespace OrdinalHierarchy

variable {n : ℕ} (H : OrdinalHierarchy μ n) (i : Fin n) (A : RealizedTable μ μ Γ)
    (a : TypedBoundary j A.display.proj) (ha : IsReedyFibration a.proj) (small : A.Small (H.size i))

noncomputable def restrictionName (ha : IsReedyFibration a.proj) (small : A.Small (H.size i)) :
    H.Code Γ i :=
  H.name i (A.restriction a ha) (A.restriction_small a ha small)

theorem decode_restrictionName :
    H.decode i (H.restrictionName i A a ha small) = A.restriction a ha :=
  H.decode_name _ (A.restriction_small a ha small)

theorem subst_restrictionName [Mono j] (face : IsPullback k j' j σ)
    (hb : IsReedyFibration (a.pull face (A.display_reindex σ)).proj) :
    H.subst σ (H.restrictionName i A a ha small) =
      H.restrictionName i (A.reindex σ) (a.pull face (A.display_reindex σ)) hb
        (small.reindex σ) := by
  apply H.decode_injective
  rw [H.decode_subst, H.decode_restrictionName]
  exact (A.restriction_reindex a ha face hb).trans
    (H.decode_restrictionName i (A.reindex σ) (a.pull face (A.display_reindex σ)) hb
      (small.reindex σ)).symm

/-- The geometric case needs no extra lifting hypotheses. The two
horizontal pullbacks supply both restricted fibrations, and the equality
is already in the type of level sections. -/
theorem subst_horizontalRestrictionName {U K : SSet.{u}} {m : U ⟶ K} [Mono m]
    {s : S ⟶ verticallyDiscrete.obj U} {g : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback s j (verticallyDiscrete.map m) g) (face : IsPullback k j' j σ) :
    H.subst σ (H.restrictionName i A a (a.horizontal_reedy h A.display.reedy) small) =
      H.restrictionName i (A.reindex σ) (a.pull face (A.display_reindex σ))
        ((a.pull face (A.display_reindex σ)).horizontal_reedy (face.paste_horiz h)
          (A.reindex σ).display.reedy) (small.reindex σ) := by
  have := mono_horizontal h
  exact H.subst_restrictionName i A a _ small face _

end OrdinalHierarchy

end RzkBridge
