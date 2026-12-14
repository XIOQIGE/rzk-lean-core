import RzkBridge.OrdinalFunctions
import RzkBridge.VerticalLifting
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import RzkBridge.LowerCoherence
import Semantics.DependentTypes

/-!
# Unit and homogeneous identity types on ordinal displays

The unit is pulled back from the point. Identity types use vertical
paths as in §§2–3 of directed-type-theory language.md at d36f28c4.
All cells of a representable cylinder contribute to the selected graph.
Substitution preserves that graph and the two prescribed endpoints.
The ambient and coding bounds for paths are separately inaccessible.

A cylinder map represents a path in the fiber precisely when its projection
is constant in the interval coordinate and its two ends are prescribed.
Pulling the three tests back together represents these paths over any base.
-/

section Unit
open CategoryTheory Cardinal LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge

universe u

noncomputable section

variable {μ κ : Cardinal.{u}} {Γ Δ : BisimplicialSet.{u}}

private def unitDisplay (hμ : 1 < μ) : SmallReedyDisplay pointContext.{u} μ where
  total := pointContext
  proj := pointContextIsTerminal.from _
  reedy := by
    rw [pointContextIsTerminal.hom_ext (pointContextIsTerminal.from _) (𝟙 pointContext)]
    exact isReedyFibration_of_isIso _
  small x := by
    apply lift_lt.mpr
    refine (mk_le_of_injective Subtype.val_injective).trans_lt ?_
    change #PUnit.{u+1} < μ
    rwa [mk_eq_one]

private def unitTables (hμ : 1 < μ) : OrdinalFamily μ pointContext :=
  OrdinalFamily.ofCharts (unitDisplay hμ) ((unitDisplay hμ).ordinalCharts le_rfl)

/-- Pull back the identity display on the point. Its sections correspond to
maps to the point, even if the context is not Reedy fibrant. -/
def ordinalUnitFamily (hμ : 1 < μ) : UnitFamily (ordinalSplit μ) where
  form := (unitTables hμ).U
  element Γ := ((unitTables hμ).sections Γ).symm (pointContextIsTerminal.from Γ)
  unique {Γ} _ := ((unitTables hμ).sections Γ).injective (pointContextIsTerminal.hom_ext _ _)
  form_reindex := (unitTables hμ).stable

theorem ordinalUnitFamily_small (hμ : 1 < μ) (hκ : 1 < κ) (Γ : BisimplicialSet.{u}) :
    RealizedTable.Small κ ((ordinalUnitFamily hμ).form Γ) := by
  change ((unitTables hμ).U Γ).Small κ
  intro m n x
  rw [mk_congr (fiberEquiv ((unitTables hμ).cartesian Γ) x)]
  exact (unitDisplay hκ).small _

namespace OrdinalHierarchy

variable {height : ℕ} (H : OrdinalHierarchy μ (height + 1))

include H in
theorem unitBound : 1 < μ :=
  one_lt_aleph0.trans_le ((H.infinite 0).trans (H.le 0))

theorem unitSmall (Γ : BisimplicialSet.{u}) :
    RealizedTable.Small (H.size 0) ((ordinalUnitFamily H.unitBound).form Γ) :=
  ordinalUnitFamily_small H.unitBound (one_lt_aleph0.trans_le (H.infinite 0)) Γ

/-- Unit is named already in the bottom universe. -/
def unitName (Γ : BisimplicialSet.{u}) : H.Code Γ 0 :=
  H.name 0 _ (H.unitSmall Γ)

theorem decode_unitName (Γ : BisimplicialSet.{u}) :
    H.decode 0 (H.unitName Γ) = (ordinalUnitFamily H.unitBound).form Γ :=
  H.decode_name _ (H.unitSmall Γ)

theorem subst_unitName (g : Δ ⟶ Γ) : H.subst g (H.unitName Γ) = H.unitName Δ := by
  apply H.decode_injective
  rw [H.decode_subst, H.decode_unitName, H.decode_unitName]
  exact (ordinalUnitFamily H.unitBound).form_reindex g

end OrdinalHierarchy

end

end RzkBridge
end Unit

open CategoryTheory Limits MonoidalCategory Semantics
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.VerticalPath

universe u

variable {Γ E T U : BisimplicialSet.{u}}

private noncomputable def paths : BisimplicialSet.{u} ⥤ BisimplicialSet.{u} :=
  (Functor.whiskeringRight Degree SSet SSet).obj (ihom (Δ[1] : SSet.{u}))

private noncomputable def adj : tensorRight verticalInterval.{u} ⊣ paths :=
  Adjunction.whiskerRight Degree ((ihom.adjunction (Δ[1] : SSet.{u})).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight _))

private noncomputable def endpoint (E : BisimplicialSet.{u}) (i : Fin 2) :
    paths.obj E ⟶ E :=
  verticalEndpoint _ i ≫ adj.counit.app E

private theorem comp_endpoint (s : T ⟶ paths.obj E) (i : Fin 2) :
    s ≫ endpoint E i = verticalEndpoint T i ≫ (adj.homEquiv T E).symm s := by
  rw [Adjunction.homEquiv_counit]
  change _ = verticalEndpoint T i ≫ (s ▷ verticalInterval) ≫ adj.counit.app E
  rw [verticalEndpoint_whiskerRight_assoc]
  rfl

private theorem lift_eq_iff {f g : T ⟶ Γ} {h k : T ⟶ E} :
    lift f h = lift g k ↔ f = g ∧ h = k := by
  change CartesianMonoidalCategory.liftEquiv (f, h) =
    CartesianMonoidalCategory.liftEquiv (g, k) ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private noncomputable def overPullback {X : BisimplicialSet.{u}}
    (f : E ⟶ X) (g : Γ ⟶ X) (τ : T ⟶ Γ) :
    Over (pullback.snd f g) τ ≃ Over f (τ ≫ g) where
  toFun s := ⟨s.val ≫ pullback.fst f g, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.property]⟩
  invFun s := ⟨pullback.lift s.val τ s.property, pullback.lift_snd _ _ _⟩
  left_inv s := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans s.property.symm))
  right_inv s := Subtype.ext (pullback.lift_fst _ _ _)

variable (p : E ⟶ Γ) (a b : Γ ⟶ E)

private noncomputable def tests : paths.obj E ⟶ paths.obj Γ ⊗ (E ⊗ E) :=
  lift (paths.map p) (lift (endpoint E 0) (endpoint E 1))

private noncomputable def prescribed : Γ ⟶ paths.obj Γ ⊗ (E ⊗ E) :=
  lift (adj.homEquiv Γ Γ (fst Γ verticalInterval)) (lift a b)

/-- The total space of vertical paths over constant base paths, with ends a and b. -/
noncomputable def total : BisimplicialSet.{u} := pullback (tests p) (prescribed a b)

/-- A path remembers the parameter at which the two ends are specified. -/
noncomputable def proj : total p a b ⟶ Γ := pullback.snd (tests p) (prescribed a b)

variable (τ : T ⟶ Γ)

/-- Generalized sections are exactly the cylinder maps over the base with both ends fixed. -/
noncomputable def sectionEquiv :
    Over (proj p a b) τ ≃ {f : T ⊗ verticalInterval ⟶ E //
      f ≫ p = fst T verticalInterval ≫ τ ∧ verticalEndpoint T 0 ≫ f = τ ≫ a ∧
      verticalEndpoint T 1 ≫ f = τ ≫ b} := by
  refine (overPullback (tests p) (prescribed a b) τ).trans
    ((adj.homEquiv T E).symm.subtypeEquiv ?_)
  intro s
  simp only [tests, prescribed, CartesianMonoidalCategory.comp_lift, lift_eq_iff, comp_endpoint]
  rw [← (adj.homEquiv T Γ).symm.injective.eq_iff, adj.homEquiv_naturality_right_symm,
    adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rfl

theorem sectionEquiv_precompose (s : Over (proj p a b) τ) (g : U ⟶ T) :
    (sectionEquiv p a b (g ≫ τ) (precompose s g)).val =
      (g ▷ verticalInterval) ≫ (sectionEquiv p a b τ s).val := by
  exact adj.homEquiv_naturality_left_symm g (s.val ≫ pullback.fst (tests p) (prescribed a b))

variable {p a b τ}

/-- The pushout-product lift respects the entire prescribed boundary. -/
theorem reedy (hp : IsReedyFibration p) (ha : a ≫ p = 𝟙 Γ) (hb : b ≫ p = 𝟙 Γ) :
    IsReedyFibration (proj p a b) := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
  intro X Y j hj
  refine ⟨fun {x y} sq => ?_⟩
  let top : Over (proj p a b) (j ≫ y) := ⟨x, sq.w⟩
  let f := sectionEquiv p a b _ top
  obtain ⟨g, h, hg⟩ := exists_lift hp ha hb hj y f.val f.property.1
    (f.property.2.1.trans (Category.assoc _ _ _))
    (f.property.2.2.trans (Category.assoc _ _ _))
  let d := (sectionEquiv p a b y).symm ⟨g, hg⟩
  refine CommSq.HasLift.mk' ⟨d.val, ?_, d.property⟩
  suffices precompose d j = top from congrArg Subtype.val this
  apply (sectionEquiv p a b _).injective
  apply Subtype.ext
  rw [sectionEquiv_precompose, show sectionEquiv p a b y d = ⟨g, hg⟩ from
    Equiv.apply_symm_apply _ _]
  exact h

variable {κ : Cardinal.{u}} {m n : Degree}

private noncomputable def probe (q : E ⟶ Γ) (x : (Γ.obj m).obj n) :
    Fiber q x ↪ Over q (bisimplexMap x) where
  toFun z := ⟨bisimplexMap z.val, (bisimplexMap_natural q z.val).symm.trans
    (congrArg bisimplexMap z.property)⟩
  inj' _ _ h := Subtype.ext ((bisimplexEquiv _ _ E).symm.injective (congrArg Subtype.val h))

private theorem small_fst (hκ : κ.IsInaccessible) (T : BisimplicialSet.{u}) :
    HasSmallFibers (fst T verticalInterval) κ := by
  intro i j x
  let f : Fiber (fst T verticalInterval) x → (Δ[1] : SSet.{u}).obj j := fun z => z.val.2
  have inj : Function.Injective f := fun z w h =>
    Subtype.ext (Prod.ext (z.property.trans w.property.symm) h)
  rw [Cardinal.lift_id, Cardinal.lift_id]
  let : Finite ((Δ[1] : SSet.{u}).obj j) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  exact (Cardinal.mk_le_of_injective inj).trans_lt (Cardinal.mk_lt_aleph0.trans hκ.aleph0_lt)

/-- Count all lifts from the representable cylinder. Prescribing both
endpoints can only decrease their number. -/
theorem small (hκ : κ.IsInaccessible) (hp : HasSmallFibers p κ) (a b : Γ ⟶ E) :
    HasSmallFibers (proj p a b) κ := by
  intro i j x
  let t := bisimplexMap x
  let F := fst (bisimplex i.unop.len j.unop.len) verticalInterval
  let e := (probe (proj p a b) x).trans (sectionEquiv p a b t).toEmbedding
  let g : Fiber (proj p a b) x → Over p (F ≫ t) := fun z => ⟨(e z).val, (e z).property.1⟩
  have inj : Function.Injective g := fun _ _ h =>
    e.injective (Subtype.ext (congrArg (fun u : Over p (F ≫ t) => u.val) h))
  exact (Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective inj)).trans_lt
    (mk_lifts_lt_of_small_bisimplex hκ F (small_fst hκ _) p hp _)


variable {μ : Cardinal.{u}} {Δ : BisimplicialSet.{u}} (A : RealizedTable μ μ Γ)
  (a b : Section (ordinalSplit μ) A)

/-- Commuting cylinders, including the endpoints at the given test. -/
abbrev Body (τ : T ⟶ Γ) :=
  {f : T ⊗ verticalInterval ⟶ A.display.total //
    f ≫ A.display.proj = fst T verticalInterval ≫ τ ∧
    verticalEndpoint T 0 ≫ f = τ ≫ a.val ∧ verticalEndpoint T 1 ≫ f = τ ≫ b.val}

noncomputable abbrev projection := proj A.display.proj a.val b.val

noncomputable def realize (τ : T ⟶ Γ) :
    Over (projection A a b) τ ≃ Body A a b τ :=
  sectionEquiv _ _ _ _

private theorem realize_congr {τ τ' : T ⟶ Γ}
    {s : Over (projection A a b) τ} {t : Over (projection A a b) τ'} (h : s.val = t.val) :
    (realize A a b τ s).val = (realize A a b τ' t).val := by
  have eq := s.property.symm.trans ((congrArg (· ≫ projection A a b) h).trans t.property)
  subst τ'
  rw [show s = t from Subtype.ext h]

variable (σ : Δ ⟶ Γ)

private theorem pair (a : Section (ordinalSplit μ) A) :
    ((ordinalComprehension μ).reindex σ a).val ≫ A.property.regular.reindexMap σ =
      σ ≫ a.val :=
  (ordinalComprehension μ).pair_reindex σ a

local notation "re" => Semantics.Comprehension.reindex (ordinalComprehension μ) σ

/-- Project a path along the comparison of displays, or pull a path
back using its fixed base map. Both specified endpoint equations lift. -/
noncomputable def changeBody (τ : T ⟶ Δ) :
    Body (A.reindex σ) (re a) (re b) τ ≃ Body A a b (τ ≫ σ) := by
  let h := A.display_reindex σ
  refine ⟨fun f => ⟨f.val ≫ A.property.regular.reindexMap σ, ?_⟩,
    fun f => ⟨h.lift f.val (fst T verticalInterval ≫ τ)
      (f.property.1.trans (Category.assoc _ _ _).symm), ?_⟩, ?_, ?_⟩
  · obtain ⟨f, hf, u₀, u₁⟩ := f
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · erw [Category.assoc, h.w, ← Category.assoc, hf, Category.assoc]
    · erw [← Category.assoc, u₀, Category.assoc, pair, Category.assoc]
    · erw [← Category.assoc, u₁, Category.assoc, pair, Category.assoc]
  · obtain ⟨f, hf, u₀, u₁⟩ := f
    dsimp only
    refine ⟨h.lift_snd _ _ _, h.hom_ext ?_ ?_, h.hom_ext ?_ ?_⟩
    · erw [Category.assoc, h.lift_fst, u₀, Category.assoc, Category.assoc, pair]
      rfl
    · erw [Category.assoc, h.lift_snd, ← Category.assoc, verticalEndpoint_fst T 0, Category.id_comp,
        Category.assoc, show (re a).val ≫ (A.reindex σ).display.proj = 𝟙 Δ from (re a).property,
        Category.comp_id]
    · erw [Category.assoc, h.lift_fst, u₁, Category.assoc, Category.assoc, pair]
      rfl
    · erw [Category.assoc, h.lift_snd, ← Category.assoc, verticalEndpoint_fst T 1, Category.id_comp,
        Category.assoc, show (re b).val ≫ (A.reindex σ).display.proj = 𝟙 Δ from (re b).property,
        Category.comp_id]
  · intro f
    exact Subtype.ext (h.hom_ext (h.lift_fst _ _ _) ((h.lift_snd _ _ _).trans f.property.1.symm))
  · intro f
    exact Subtype.ext (h.lift_fst _ _ _)

noncomputable def compareEquiv (τ : T ⟶ Δ) :
    Over (projection (A.reindex σ) (re a) (re b)) τ ≃ Over (projection A a b) (τ ≫ σ) :=
  (realize _ _ _ _).trans ((changeBody A a b σ τ).trans (realize A a b _).symm)

theorem realize_compare (τ : T ⟶ Δ) (s : Over (projection (A.reindex σ) (re a) (re b)) τ) :
    (realize A a b _ (compareEquiv A a b σ τ s)).val =
      (realize _ _ _ _ s).val ≫ A.property.regular.reindexMap σ :=
  congrArg Subtype.val ((realize A a b _).apply_symm_apply
    (changeBody A a b σ τ (realize _ _ _ _ s)))

noncomputable def pullMap :
    total (A.reindex σ).display.proj (re a).val (re b).val ⟶
      total A.display.proj a.val b.val :=
  (compareEquiv A a b σ _ ⟨𝟙 _, Category.id_comp _⟩).val

theorem pullMap_over :
    pullMap A a b σ ≫ projection A a b = projection (A.reindex σ) (re a) (re b) ≫ σ :=
  (compareEquiv A a b σ _ ⟨𝟙 _, Category.id_comp _⟩).property

private theorem realize_pre {τ : T ⟶ Γ} {ρ : U ⟶ Γ}
    (s : Over (projection A a b) τ) (t : Over (projection A a b) ρ)
    (g : U ⟶ T) (w : t.val = g ≫ s.val) :
    (realize A a b ρ t).val = (g ▷ verticalInterval) ≫ (realize A a b τ s).val :=
  (realize_congr A a b (t := precompose s g) w).trans (sectionEquiv_precompose _ _ _ _ s g)

theorem compare_val (τ : T ⟶ Δ) (s : Over (projection (A.reindex σ) (re a) (re b)) τ) :
    (compareEquiv A a b σ τ s).val = s.val ≫ pullMap A a b σ := by
  let q := projection (A.reindex σ) (re a) (re b)
  let u : Over q q := ⟨𝟙 _, Category.id_comp _⟩
  let v := compareEquiv A a b σ q u
  let z : Over (projection A a b) (τ ≫ σ) := ⟨s.val ≫ v.val,
    (Category.assoc _ _ _).trans ((congrArg (s.val ≫ ·) v.property).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) s.property)))⟩
  suffices compareEquiv A a b σ τ s = z from congrArg Subtype.val this
  apply (realize A a b _).injective
  apply Subtype.ext
  refine (realize_compare A a b σ τ s).trans (Eq.trans ?_ (realize_pre A a b v z s.val rfl).symm)
  exact (congrArg (· ≫ A.property.regular.reindexMap σ)
    (realize_pre _ _ _ u s s.val (Category.comp_id _).symm)).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((s.val ▷ verticalInterval) ≫ ·) (realize_compare A a b σ q u).symm))

theorem pull_cartesian : IsPullback (pullMap A a b σ)
    (projection (A.reindex σ) (re a) (re b)) (projection A a b) σ := by
  apply IsPullback.of_isLimit' ⟨pullMap_over A a b σ⟩
  refine PullbackCone.IsLimit.mk _
    (fun s => ((compareEquiv A a b σ s.snd).symm ⟨s.fst, s.condition⟩).val) ?_ ?_ ?_
  · intro s
    erw [← compare_val, Equiv.apply_symm_apply]
  · intro s
    exact ((compareEquiv A a b σ s.snd).symm ⟨s.fst, s.condition⟩).property
  · intro s u h₁ h₂
    apply congrArg Subtype.val
      (show (⟨u, h₂⟩ : Over (projection (A.reindex σ) (re a) (re b)) s.snd) = _ from ?_)
    apply (compareEquiv A a b σ s.snd).eq_symm_apply.mpr
    exact Subtype.ext ((compare_val _ _ _ _ _ _).trans h₁)

abbrev Graph (μ : Cardinal.{u}) (T : BisimplicialSet.{u}) :=
  ∀ i j : Degree, ((T ⊗ verticalInterval).obj i).obj j → μ.ord.ToType

/-- Record selected labels on all cells of the test cylinder. -/
noncomputable def graph (τ : T ⟶ Γ) (s : Over (projection A a b) τ) : Graph μ T :=
  fun i j x => (((realize A a b τ s).val.app i).app j x).2.1

theorem graph_injective (τ : T ⟶ Γ) : Function.Injective (graph A a b τ) := by
  intro s t h
  apply (realize A a b τ).injective
  apply Subtype.ext
  ext i j x
  apply OrdinalTable.cell_ext (T := A.val) _ (congrFun (congrFun (congrFun h i) j) x)
  exact congrArg (fun g => (g.app i).app j x)
    ((realize A a b τ s).property.1.trans (realize A a b τ t).property.1.symm)

noncomputable def labels (x : (Γ.obj m).obj n) :
    Fiber (projection A a b) x ↪ Graph μ (bisimplex m.unop.len n.unop.len) :=
  (probe _ x).trans ⟨_, graph_injective A a b (bisimplexMap x)⟩

theorem labels_compare (x : (Δ.obj m).obj n)
    (z : Fiber (projection (A.reindex σ) (re a) (re b)) x) :
    labels A a b ((σ.app m).app n x) (fiberEquiv (pull_cartesian A a b σ) x z) =
      labels (A.reindex σ) (re a) (re b) x z := by
  let s := probe _ x z
  have eq := realize_congr A a b
    (s := probe (projection A a b) ((σ.app m).app n x) (fiberEquiv (pull_cartesian A a b σ) x z))
    (t := compareEquiv A a b σ _ s)
    ((bisimplexMap_natural (pullMap A a b σ) z.val).trans (compare_val A a b σ _ s).symm)
  have e := eq.trans (realize_compare A a b σ _ s)
  funext i j w
  exact congrArg (fun g => ((g.app i).app j w).2.1) e

variable (hμ : μ.IsInaccessible)

noncomputable def display (hμ : μ.IsInaccessible) : SmallReedyDisplay Γ μ where
  total := total A.display.proj a.val b.val
  proj := projection A a b
  reedy := reedy A.display.reedy a.property b.property
  small := small hμ A.display.small _ _

noncomputable def charts (hμ : μ.IsInaccessible) : OrdinalCharts μ μ (projection A a b) where
  chart x := OrdinalChart.ofRange (labels A a b x)
    (Cardinal.lift_lt.mp ((display A a b hμ).small x))

noncomputable def form (hμ : μ.IsInaccessible) : RealizedTable μ μ Γ :=
  RealizedTable.ofCharts (display A a b hμ) (charts A a b hμ)

noncomputable def comparison (hμ : μ.IsInaccessible) :
    total A.display.proj a.val b.val ⟶ (form A a b hμ).display.total :=
  (charts A a b hμ).comparison

theorem comparison_pullback :
    IsPullback (comparison A a b hμ) (projection A a b)
      (form A a b hμ).display.proj (𝟙 Γ) :=
  (charts A a b hμ).comparison_isPullback

theorem form_small (hκ : κ.IsInaccessible) (h : A.Small κ) :
    (form A a b hμ).Small κ := by
  intro i j x
  have eq := Cardinal.mk_congr (fiberEquiv (comparison_pullback A a b hμ) x)
  change Cardinal.mk (Fiber (projection A a b) x) =
    Cardinal.mk (Fiber (form A a b hμ).display.proj x) at eq
  rw [← eq]
  exact small hκ h a.val b.val x

theorem charts_pull :
    (charts A a b hμ).restrict (pull_cartesian A a b σ) =
      charts (A.reindex σ) (re a) (re b) hμ := by
  apply OrdinalCharts.ext
  funext i j x
  let D := display A a b hμ
  let D' := display (A.reindex σ) (re a) (re b) hμ
  exact OrdinalChart.ofRange_comap (labels A a b ((σ.app i).app j x))
    (Cardinal.lift_lt.mp (D.small ((σ.app i).app j x))) (fiberEquiv (pull_cartesian A a b σ) x)
    _ (Cardinal.lift_lt.mp (D'.small x)) (labels_compare A a b σ x)

/-- Equality of the chosen tables, including both restriction actions. -/
theorem form_reindex :
    (form A a b hμ).reindex σ = form (A.reindex σ) (re a) (re b) hμ := by
  refine (RealizedTable.ofCharts_reindex (display A a b hμ) (charts A a b hμ)
    (pull_cartesian A a b σ)).trans ?_
  apply Subtype.ext
  apply congrArg OrdinalCharts.table
  exact charts_pull A a b σ hμ

private theorem comparison_natural {D : SmallReedyDisplay Γ μ} {D' : SmallReedyDisplay Δ μ}
    {f : D'.total ⟶ D.total} (h : IsPullback f D'.proj D.proj σ)
    (C : OrdinalCharts μ μ D.proj) (C' : OrdinalCharts μ μ D'.proj)
    (hc : C.restrict h = C')
    (e : (RealizedTable.ofCharts D C).reindex σ = RealizedTable.ofCharts D' C') :
    C'.comparison ≫ changeSource (M := ordinalSplit μ) e
      ((RealizedTable.ofCharts D C).property.regular.reindexMap σ) = f ≫ C.comparison := by
  ext i j z
  have k := RealizedTable.reindexMap_cell (RealizedTable.ofCharts D C) σ e
    ((C'.comparison.app i).app j z)
  refine OrdinalTable.cell_ext (T := (RealizedTable.ofCharts D C).val)
    (k.1.trans (congrArg (fun g => (g.app i).app j z) h.w.symm)) (k.2.trans ?_)
  let x := ((D'.proj.app i).app j z)
  change (C'.chart x).label ⟨z, rfl⟩ = _
  rw [← hc]
  exact C.label_congr (fiberEquiv h x ⟨z, rfl⟩) ⟨_, rfl⟩ rfl

theorem comparison_reindex :
    comparison (A.reindex σ) (re a) (re b) hμ ≫
      changeSource (M := ordinalSplit μ) (form_reindex A a b σ hμ)
        ((form A a b hμ).property.regular.reindexMap σ) =
    pullMap A a b σ ≫ comparison A a b hμ := by
  exact comparison_natural σ (D := display A a b hμ) (D' := display (A.reindex σ) (re a) (re b) hμ)
    (pull_cartesian A a b σ) _ _ (charts_pull A a b σ hμ) (form_reindex A a b σ hμ)

noncomputable def present (τ : T ⟶ Γ) :
    Over (projection A a b) τ ≃ Over (form A a b hμ).display.proj τ := by
  letI : IsIso (comparison A a b hμ) := (charts A a b hμ).comparison_isIso
  let u := asIso (comparison A a b hμ)
  have h : u.hom ≫ (form A a b hμ).display.proj = projection A a b :=
    (comparison_pullback A a b hμ).w.trans (Category.comp_id _)
  refine ⟨fun z => ⟨z.val ≫ u.hom, ?_⟩, fun z => ⟨z.val ≫ u.inv, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, h, z.property]
  · rw [Category.assoc, ← h, u.inv_hom_id_assoc, z.property]
  · intro z
    exact Subtype.ext (by dsimp only; rw [Category.assoc, u.hom_inv_id, Category.comp_id])
  · intro z
    exact Subtype.ext (by dsimp only; rw [Category.assoc, u.inv_hom_id, Category.comp_id])

/-- Generalized elements of the selected path display are actual paths
in the fiber with the prescribed endpoints. -/
noncomputable def pathsOver (τ : T ⟶ Γ) :
    Over (form A a b hμ).display.proj τ ≃ Body A a b τ :=
  (present A a b hμ τ).symm.trans (realize A a b τ)

theorem pathsOver_precompose (τ : T ⟶ Γ) (s : Over (form A a b hμ).display.proj τ)
    (g : U ⟶ T) :
    (pathsOver A a b hμ (g ≫ τ) (precompose s g)).val =
      (g ▷ verticalInterval) ≫ (pathsOver A a b hμ τ s).val := by
  exact realize_pre A a b ((present A a b hμ τ).symm s)
    ((present A a b hμ (g ≫ τ)).symm (precompose s g))
    g (Category.assoc _ _ _)

/-- Ordinary sections are cylinders at the identity test. -/
noncomputable def sections : Section (ordinalSplit μ) (form A a b hμ) ≃ Body A a b (𝟙 Γ) :=
  pathsOver A a b hμ (𝟙 Γ)

private noncomputable def constant : Body A a a (𝟙 Γ) :=
  ⟨fst Γ verticalInterval ≫ a.val,
    (Category.assoc _ _ _).trans (congrArg (fst Γ verticalInterval ≫ ·) a.property),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.val) (verticalEndpoint_fst Γ 0)),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.val) (verticalEndpoint_fst Γ 1))⟩

noncomputable def refl : Section (ordinalSplit μ) (form A a a hμ) :=
  (sections A a a hμ).symm (constant A a)

theorem sections_refl : (sections A a a hμ (refl A a hμ)).val = fst Γ verticalInterval ≫ a.val :=
  congrArg Subtype.val ((sections A a a hμ).apply_symm_apply (constant A a))

private theorem constant_map :
    ((realize _ _ _ _).symm (constant (A.reindex σ) (re a))).val ≫ pullMap A a a σ =
      σ ≫ ((realize A a a _).symm (constant A a)).val := by
  let u := (realize A a a _).symm (constant A a)
  let v := (realize _ _ _ _).symm (constant (A.reindex σ) (re a))
  let z : Over (projection A a a) (𝟙 Δ ≫ σ) := ⟨σ ≫ u.val, by
    rw [Category.assoc, u.property, Category.comp_id, Category.id_comp]⟩
  refine (compare_val A a a σ _ v).symm.trans ?_
  suffices compareEquiv A a a σ _ v = z from congrArg Subtype.val this
  apply (realize A a a _).injective
  apply Subtype.ext
  refine (realize_compare A a a σ _ v).trans (Eq.trans ?_ (realize_pre A a a u z σ rfl).symm)
  have hv : (realize _ _ _ _ v).val = fst Δ verticalInterval ≫ (re a).val :=
    congrArg Subtype.val ((realize _ _ _ _).apply_symm_apply (constant (A.reindex σ) (re a)))
  have hu : (realize A a a _ u).val = fst Γ verticalInterval ≫ a.val :=
    congrArg Subtype.val ((realize _ _ _ _).apply_symm_apply (constant A a))
  erw [hv, hu, Category.assoc, pair, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rfl

theorem refl_reindex :
    ((ordinalComprehension μ).reindex σ (refl A a hμ)).transport (form_reindex A a a σ hμ) =
      refl (A.reindex σ) (re a) hμ := by
  apply (ordinalComprehension μ).reindex_of_map
  let v := (realize _ _ _ _).symm (constant (A.reindex σ) (re a))
  let u := (realize A a a _).symm (constant A a)
  change (v.val ≫ comparison (A.reindex σ) (re a) (re a) hμ) ≫
    changeSource (M := ordinalSplit μ) (form_reindex A a a σ hμ)
      ((form A a a hμ).property.regular.reindexMap σ) = σ ≫ u.val ≫ comparison A a a hμ
  exact (Category.assoc _ _ _).trans
    ((congrArg (v.val ≫ ·) (comparison_reindex A a a σ hμ)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ comparison A a a hμ)
        (constant_map A a σ)).trans (Category.assoc _ _ _))))

end RzkBridge.VerticalPath

namespace RzkBridge

universe u

variable {μ : Cardinal.{u}} {Γ Δ : BisimplicialSet.{u}}

/-- Homogeneous identity types are vertical paths in the displayed fiber. -/
noncomputable def ordinalIdentityTypes (hμ : μ.IsInaccessible) :
    IdentityTypes (ordinalComprehension μ) where
  form {_ A} a b := VerticalPath.form A a b hμ
  refl {_ A} a := VerticalPath.refl A a hμ
  form_reindex {_ _} σ {_} a b := VerticalPath.form_reindex _ a b σ hμ
  refl_reindex {_ _} σ {_} a := VerticalPath.refl_reindex _ a σ hμ

namespace OrdinalHierarchy

variable {height : ℕ} (H : OrdinalHierarchy μ height) (i : Fin height)
    (A : RealizedTable μ μ Γ) (a b : Section (ordinalSplit μ) A)
    (hμ : μ.IsInaccessible) (hi : (H.size i).IsInaccessible) (h : A.Small (H.size i))

noncomputable def idName (hμ : μ.IsInaccessible) (hi : (H.size i).IsInaccessible)
    (h : A.Small (H.size i)) : H.Code Γ i :=
  H.name i (VerticalPath.form A a b hμ) (VerticalPath.form_small A a b hμ hi h)

theorem decode_idName :
    H.decode i (H.idName i A a b hμ hi h) = (ordinalIdentityTypes hμ).form a b :=
  H.decode_name _ (VerticalPath.form_small A a b hμ hi h)

theorem subst_idName (σ : Δ ⟶ Γ) :
    H.subst σ (H.idName i A a b hμ hi h) =
      H.idName i (A.reindex σ) ((ordinalComprehension μ).reindex σ a)
        ((ordinalComprehension μ).reindex σ b) hμ hi (h.reindex σ) := by
  apply H.decode_injective
  rw [H.decode_subst, H.decode_idName, H.decode_idName]
  exact (ordinalIdentityTypes hμ).form_reindex σ a b

theorem lift_idName {j : Fin height} (le : i ≤ j) (hj : (H.size j).IsInaccessible) :
    H.lift le (H.idName i A a b hμ hi h) = H.idName j A a b hμ hj (h.mono (H.mono le)) := by
  apply H.decode_injective
  rw [H.decode_lift, H.decode_idName, H.decode_idName]

end OrdinalHierarchy
end RzkBridge
