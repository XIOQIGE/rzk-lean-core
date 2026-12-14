import RzkBridge.OrdinalFunctions
import RzkBridge.OrdinalRestrictionTerms
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Products over a fixed horizontal shape

The square presents the actual product context, including when it is
given by a different choice of pullback. Coordinates in the shape do
not change under substitution. We retain these coordinates and the
selected value labels at every test cell in the section graph.
This implements the fixed, unmarked case of §2 of language.md in
directed-type-theory at d36f28c4. A guard here picks a fixed simplicial
subset. Varying domains and marked sections need additional arguments.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces Semantics
open RzkBridge.SmallReedyDisplay RzkBridge.DependentProduct

open scoped Simplicial
open Opposite

namespace RzkBridge

universe u

section
/-- The matching map of a fixed horizontal shape is a map between constant
vertical simplicial sets, even when the shape has no horn fillers. -/
theorem isReedyFibrant_verticallyDiscrete (K : SSet.{u}) :
    IsReedyFibrant (verticallyDiscrete.obj K) := by
  intro n
  exact SSet.fibration_of_const (A := K.obj (op ⦋n⦌)) (B := (∂Δ[n] : SSet.{u}) ⟶ K)
    (matchingMap (verticallyDiscrete.obj K) n)

variable {K : SSet.{u}} {E Γ : BisimplicialSet.{u}}
  {s : E ⟶ verticallyDiscrete.obj K} {p : E ⟶ Γ}
  (w : IsPullback s p (pointContextIsTerminal.from (verticallyDiscrete.obj K))
    (pointContextIsTerminal.from Γ))

include w in
/-- Projection from a fixed horizontal shape over an arbitrary context. -/
theorem isReedyFibration_horizontalProjection : IsReedyFibration p :=
  isReedyFibration_of_isPullback w ((isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isReedyFibrant_verticallyDiscrete K))

include w in
/-- The size bound for a horizontal projection only counts the shape simplices. -/
theorem hasSmallFibers_horizontalProjection {κ : Cardinal.{u}}
    (small : ∀ m : Degree, Cardinal.mk (K.obj m) < κ) : HasSmallFibers p κ := by
  intro m n x
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (fiberEquiv w x)]
  exact lt_of_le_of_lt (Cardinal.mk_subtype_le _) (small m)

end

variable {μ κ : Cardinal.{u}} {Γ Δ E E' T : BisimplicialSet.{u}}
    {K : SSet.{u}} {p : E ⟶ Γ} {p' : E' ⟶ Δ} {σ : Δ ⟶ Γ} {e : E' ⟶ E}

/-- A presentation of Γ × D K. The size bound concerns K alone. -/
structure HorizontalShape (μ : Cardinal.{u}) (K : SSet.{u}) (p : E ⟶ Γ) where
  coord : E ⟶ verticallyDiscrete.obj K
  square : IsPullback coord p (pointContextIsTerminal.from _) (pointContextIsTerminal.from Γ)
  size : ∀ m : Degree, Cardinal.mk (K.obj m) < μ

namespace HorizontalShape

variable (P : HorizontalShape μ K p) (B : RealizedTable μ μ E)

def pull (hp : IsPullback e p' p σ) : HorizontalShape μ K p' where
  coord := e ≫ P.coord
  square := by
    have h := hp.paste_horiz P.square
    rwa [pointContextIsTerminal.hom_ext (σ ≫ _) (pointContextIsTerminal.from Δ)] at h
  size := P.size

abbrev Graph (μ : Cardinal.{u}) (K : SSet.{u}) (T : BisimplicialSet.{u}) :=
  ∀ m n : Degree, Set ((T.obj m).obj n × K.obj m × μ.ord.ToType)

noncomputable def sectionGraph (τ : T ⟶ Γ)
    (s : Over B.display.proj (pullback.snd τ p)) : Graph μ K T :=
  fun m n => Set.range fun z =>
    (((pullback.fst τ p).app m).app n z,
      ((P.coord.app m).app n (((pullback.snd τ p).app m).app n z)),
      ((s.val.app m).app n z).2.1)

theorem sectionGraph_injective (τ : T ⟶ Γ) :
    Function.Injective (P.sectionGraph B τ) := by
  intro s t h
  apply Subtype.ext
  ext m n z
  have eq := congrFun (congrFun h m) n
  obtain ⟨w, hw⟩ := (congrArg (fun S => _ ∈ S) eq).mp
    (show _ ∈ P.sectionGraph B τ s m n from Set.mem_range_self z)
  obtain ⟨hz, hi, hv⟩ := Prod.mk.inj hw |>.imp_right Prod.mk.inj
  have cart := (IsPullback.of_hasPullback τ p).map (bidegree m n)
  have same : w = z := by
    apply Types.ext_of_isPullback cart hz
    apply Types.ext_of_isPullback (P.square.map (bidegree m n)) hi
    exact (ConcreteCategory.congr_hom cart.w w).symm.trans
      ((congrArg ((τ.app m).app n ·) hz).trans (ConcreteCategory.congr_hom cart.w z))
  subst w
  apply OrdinalTable.cell_ext (T := B.val) _ hv.symm
  exact (congrArg (fun k => (k.app m).app n z) (s.property.trans t.property.symm))

theorem sectionGraph_change (hp : IsPullback e p' p σ) (τ : T ⟶ Δ)
    (s : Over (B.reindex e).display.proj (pullback.snd τ p')) :
    P.sectionGraph B (τ ≫ σ) (changeSection hp (B.display_reindex e) τ s) =
      (P.pull hp).sectionGraph (B.reindex e) τ s := by
  let h := indexSquare hp τ
  funext m n
  let a := (bidegree m n).mapIso h.isoPullback
  have fst (z) := ConcreteCategory.congr_hom
    (congrArg (fun g => (g.app m).app n) h.isoPullback_inv_fst) z
  have snd (z) := ConcreteCategory.congr_hom
    (congrArg (fun g => (g.app m).app n) h.isoPullback_inv_snd) z
  unfold sectionGraph
  refine Eq.trans ?_ ((ConcreteCategory.bijective_of_isIso a.inv).2.range_comp _)
  apply congrArg Set.range
  funext z
  exact Prod.ext (fst z).symm (Prod.ext (congrArg ((P.coord.app m).app n ·) (snd z)).symm rfl)

noncomputable def termGraph (τ : T ⟶ Γ)
    (t : Over (proj p B.display.proj) τ) : Graph μ K T :=
  P.sectionGraph B τ (applyLift p B.display.proj τ t)

theorem termGraph_compare (hp : IsPullback e p' p σ) (τ : T ⟶ Δ)
    (t : Over (proj p' (B.reindex e).display.proj) τ) :
    P.termGraph B (τ ≫ σ) (compareTerm hp (B.display_reindex e) τ t) =
    (P.pull hp).termGraph (B.reindex e) τ t := by
  unfold termGraph
  exact (congrArg (P.sectionGraph B (τ ≫ σ)) (apply_compare hp
    (B.display_reindex e) τ t)).trans (P.sectionGraph_change B hp τ _)

private theorem termGraph_congr {τ τ' : T ⟶ Γ}
    {t : Over (proj p B.display.proj) τ} {t' : Over (proj p B.display.proj) τ'}
    (h : t.val = t'.val) : P.termGraph B τ t = P.termGraph B τ' t' := by
  have eq := t.property.symm.trans ((congrArg (· ≫ proj p B.display.proj) h).trans t'.property)
  subst τ'
  rw [show t = t' from Subtype.ext h]

noncomputable def labels {m n : Degree} (x : (Γ.obj m).obj n) :
    Fiber (proj p B.display.proj) x ↪ Graph μ K (bisimplex m.unop.len n.unop.len) where
  toFun z := P.termGraph B (bisimplexMap x) (probeOver p B.display.proj x z)
  inj' := by
    intro z w h
    apply (DependentProduct.fiberEquiv p B.display.proj x).injective
    rw [← sectionEquiv_probe, ← sectionEquiv_probe]
    exact P.sectionGraph_injective B (bisimplexMap x) h

theorem labels_compare (hp : IsPullback e p' p σ) {m n : Degree} (x : (Δ.obj m).obj n)
    (z : Fiber (proj p' (B.reindex e).display.proj) x) :
    P.labels B ((σ.app m).app n x)
      (RzkBridge.fiberEquiv (pull_cartesian hp (B.display_reindex e)) x z) =
      (P.pull hp).labels (B.reindex e) x z := by
  refine Eq.trans ?_ (P.termGraph_compare B hp (bisimplexMap x) (probeOver _ _ x z))
  apply P.termGraph_congr B
  exact bisimplexMap_natural (pullMap hp (B.display_reindex e)) z.val

variable (hμ : μ.IsInaccessible)

def display : SmallReedyDisplay Γ μ where
  total := E
  proj := p
  reedy := isReedyFibration_horizontalProjection P.square
  small := hasSmallFibers_horizontalProjection P.square P.size

noncomputable def charts (hμ : μ.IsInaccessible) :
    OrdinalCharts μ μ (proj p B.display.proj) where
  chart x := OrdinalChart.ofRange (P.labels B x)
    (Cardinal.lift_lt.mp ((SmallReedyDisplay.pi hμ P.display B.display).small x))

/-- Select the graph presentation of the product over the fixed shape. -/
noncomputable def shapePi (hμ : μ.IsInaccessible) : RealizedTable μ μ Γ :=
  RealizedTable.ofCharts (SmallReedyDisplay.pi hμ P.display B.display) (P.charts B hμ)

noncomputable def comparison (hμ : μ.IsInaccessible) :
    DependentProduct.total p B.display.proj ⟶ (P.shapePi B hμ).display.total :=
  (P.charts B hμ).comparison

theorem comparison_pullback :
    IsPullback (P.comparison B hμ) (proj p B.display.proj)
      (P.shapePi B hμ).display.proj (𝟙 Γ) :=
  (P.charts B hμ).comparison_isPullback

theorem shapePi_small (hκ : κ.IsInaccessible)
    (a : ∀ m : Degree, Cardinal.mk (K.obj m) < κ) (b : B.Small κ) :
    (P.shapePi B hμ).Small κ := by
  intro m n x
  have eq := Cardinal.mk_congr (fiberEquiv (P.comparison_pullback B hμ) x)
  change Cardinal.mk (Fiber (proj p B.display.proj) x) =
    Cardinal.mk (Fiber (P.shapePi B hμ).display.proj x) at eq
  rw [← eq]
  exact DependentProduct.small p B.display.proj hκ
    (hasSmallFibers_horizontalProjection P.square a) b x

theorem charts_pull (hp : IsPullback e p' p σ) :
    (P.charts B hμ).restrict (pull_cartesian hp (B.display_reindex e)) =
      (P.pull hp).charts (B.reindex e) hμ := by
  have h := pull_cartesian hp (B.display_reindex e)
  apply OrdinalCharts.ext
  funext m n x
  let D := SmallReedyDisplay.pi hμ P.display B.display
  let D' := SmallReedyDisplay.pi hμ (P.pull hp).display (B.reindex e).display
  exact OrdinalChart.ofRange_comap (P.labels B ((σ.app m).app n x))
    (Cardinal.lift_lt.mp (D.small ((σ.app m).app n x))) (fiberEquiv h x) _
    (Cardinal.lift_lt.mp (D'.small x)) (P.labels_compare B hp x)

/-- Pull the whole product back, retaining the original shape coordinate. -/
theorem shapePi_reindex (hp : IsPullback e p' p σ) :
    (P.shapePi B hμ).reindex σ = (P.pull hp).shapePi (B.reindex e) hμ := by
  have h := pull_cartesian hp (B.display_reindex e)
  refine (RealizedTable.ofCharts_reindex (SmallReedyDisplay.pi hμ P.display B.display)
    (P.charts B hμ) h).trans ?_
  apply Subtype.ext
  apply congrArg OrdinalCharts.table
  exact P.charts_pull B hμ hp

theorem comparison_reindex (hp : IsPullback e p' p σ) :
    (P.pull hp).comparison (B.reindex e) hμ ≫
      changeSource (M := ordinalSplit μ) (P.shapePi_reindex B hμ hp)
        ((P.shapePi B hμ).property.regular.reindexMap σ) =
    pullMap hp (B.display_reindex e) ≫ P.comparison B hμ := by
  have h := pull_cartesian hp (B.display_reindex e)
  ext m n z
  have k := RealizedTable.reindexMap_cell (P.shapePi B hμ) σ (P.shapePi_reindex B hμ hp)
    ((((P.pull hp).comparison (B.reindex e) hμ).app m).app n z)
  refine OrdinalTable.cell_ext (T := (P.shapePi B hμ).val)
    (k.1.trans (congrArg (fun f => (f.app m).app n z) h.w.symm)) (k.2.trans ?_)
  let x := ((proj p' (B.reindex e).display.proj).app m).app n z
  change (((P.pull hp).charts (B.reindex e) hμ).chart x).label ⟨z, rfl⟩ = _
  rw [← P.charts_pull B hμ hp]
  exact (P.charts B hμ).label_congr (fiberEquiv h x ⟨z, rfl⟩) ⟨_, rfl⟩ rfl

private noncomputable def present :
    Over (proj p B.display.proj) (𝟙 Γ) ≃ Section (ordinalSplit μ) (P.shapePi B hμ) := by
  letI : IsIso (P.comparison B hμ) := (P.charts B hμ).comparison_isIso
  let u := asIso (P.comparison B hμ)
  have h : u.hom ≫ (P.shapePi B hμ).display.proj = proj p B.display.proj :=
    (P.comparison_pullback B hμ).w.trans (Category.comp_id _)
  refine ⟨fun z => ⟨z.val ≫ u.hom, ?_⟩, fun z => ⟨z.val ≫ u.inv, ?_⟩, ?_, ?_⟩
  · change (z.val ≫ u.hom) ≫ (P.shapePi B hμ).display.proj = 𝟙 Γ
    rw [Category.assoc, h, z.property]
  · rw [Category.assoc, ← h, u.inv_hom_id_assoc]
    exact z.property
  · intro z
    exact Subtype.ext (by dsimp only; rw [Category.assoc, u.hom_inv_id, Category.comp_id])
  · intro z
    exact Subtype.ext (by dsimp only; rw [Category.assoc, u.inv_hom_id, Category.comp_id])

/-- Abstraction and evaluation at the generic coordinate of the shape. -/
noncomputable def shapePiSections :
    Section (ordinalSplit μ) B ≃ Section (ordinalSplit μ) (P.shapePi B hμ) :=
  (currySection p B.display.proj).trans (P.present B hμ)

theorem shapePiSections_val (b : Section (ordinalSplit μ) B) :
    (P.shapePiSections B hμ b).val =
      (currySection p B.display.proj b).val ≫ P.comparison B hμ :=
  rfl

theorem shapePiSections_reindex (hp : IsPullback e p' p σ) (b : Section (ordinalSplit μ) B) :
    ((ordinalComprehension μ).reindex σ (P.shapePiSections B hμ b)).transport
      (P.shapePi_reindex B hμ hp) =
    (P.pull hp).shapePiSections (B.reindex e) hμ ((ordinalComprehension μ).reindex e b) := by
  apply (ordinalComprehension μ).reindex_of_map
  let b' := (ordinalComprehension μ).reindex e b
  change ((currySection p' (B.reindex e).display.proj b').val ≫
      (P.pull hp).comparison (B.reindex e) hμ) ≫
      changeSource (M := ordinalSplit μ) (P.shapePi_reindex B hμ hp)
        ((P.shapePi B hμ).property.regular.reindexMap σ) =
    σ ≫ (P.shapePiSections B hμ b).val
  erw [shapePiSections_val, Category.assoc, P.comparison_reindex,
    ← Category.assoc, ← Category.assoc σ]
  exact congrArg (fun k => k ≫ P.comparison B hμ)
    (currySection_map p B.display.proj hp (B.display_reindex e) b b'
      ((ordinalComprehension μ).pair_reindex e b))

theorem shapePi_apply_reindex (hp : IsPullback e p' p σ)
    (t : Section (ordinalSplit μ) (P.shapePi B hμ)) :
    ((P.pull hp).shapePiSections (B.reindex e) hμ).symm
      (((ordinalComprehension μ).reindex σ t).transport (P.shapePi_reindex B hμ hp)) =
    (ordinalComprehension μ).reindex e ((P.shapePiSections B hμ).symm t) := by
  apply ((P.pull hp).shapePiSections (B.reindex e) hμ).injective
  rw [Equiv.apply_symm_apply, ← P.shapePiSections_reindex, Equiv.apply_symm_apply]

/-- Pair an arbitrary test with a coordinate, without choosing a point of K. -/
noncomputable def pair (τ : T ⟶ Γ) (x : T ⟶ verticallyDiscrete.obj K) : T ⟶ E :=
  P.square.lift x τ (pointContextIsTerminal.hom_ext _ _)

theorem pair_coord (τ : T ⟶ Γ) (x : T ⟶ verticallyDiscrete.obj K) :
    P.pair τ x ≫ P.coord = x := P.square.lift_fst _ _ _

theorem pair_base (τ : T ⟶ Γ) (x : T ⟶ verticallyDiscrete.obj K) :
    P.pair τ x ≫ p = τ := P.square.lift_snd _ _ _

noncomputable def evaluate (τ : T ⟶ Γ) (x : T ⟶ verticallyDiscrete.obj K)
    (t : Section (ordinalSplit μ) (P.shapePi B hμ)) :
    Section (ordinalSplit μ) (B.reindex (P.pair τ x)) :=
  (ordinalComprehension μ).reindex (P.pair τ x) ((P.shapePiSections B hμ).symm t)

theorem beta (τ : T ⟶ Γ) (x : T ⟶ verticallyDiscrete.obj K)
    (b : Section (ordinalSplit μ) B) :
    P.evaluate B hμ τ x (P.shapePiSections B hμ b) =
      (ordinalComprehension μ).reindex (P.pair τ x) b := by
  rw [evaluate, Equiv.symm_apply_apply]

theorem eta (t : Section (ordinalSplit μ) (P.shapePi B hμ)) :
    P.shapePiSections B hμ ((P.shapePiSections B hμ).symm t) = t :=
  Equiv.apply_symm_apply _ _

/-- Every substitution admits a square, using the chosen pullback. -/
theorem shapePi_pullback (τ : T ⟶ Γ) :
    (P.shapePi B hμ).reindex τ =
      (P.pull (IsPullback.of_hasPullback τ p).flip).shapePi
        (B.reindex (pullback.snd τ p)) hμ :=
  P.shapePi_reindex B hμ (IsPullback.of_hasPullback τ p).flip

theorem pair_pull (hp : IsPullback e p' p σ) (τ : T ⟶ Δ)
    (x : T ⟶ verticallyDiscrete.obj K) :
    (P.pull hp).pair τ x ≫ e = P.pair (τ ≫ σ) x := by
  apply P.square.hom_ext
  · rw [Category.assoc, P.pair_coord]
    exact (P.pull hp).pair_coord τ x
  · rw [Category.assoc, hp.w, ← Category.assoc, pair_base, pair_base]

/-- After pairing back into the original display, coordinate evaluation
commutes with substitution, including a change of product presentation. -/
theorem evaluate_reindex (hp : IsPullback e p' p σ) (τ : T ⟶ Δ)
    (x : T ⟶ verticallyDiscrete.obj K) (t : Section (ordinalSplit μ) (P.shapePi B hμ)) :
    let y := (P.pull hp).pair τ x
    let t' := ((ordinalComprehension μ).reindex σ t).transport (P.shapePi_reindex B hμ hp)
    ((ordinalComprehension μ).pair y (B.reindex e)
      ((P.pull hp).evaluate (B.reindex e) hμ τ x t')).val ≫ B.property.regular.reindexMap e =
      ((ordinalComprehension μ).pair (P.pair (τ ≫ σ) x) B
        (P.evaluate B hμ (τ ≫ σ) x t)).val := by
  dsimp only [evaluate]
  rw [P.shapePi_apply_reindex]
  let z := (P.shapePiSections B hμ).symm t
  let y := (P.pull hp).pair τ x
  have h : ((ordinalComprehension μ).reindex e z).val ≫ B.property.regular.reindexMap e =
      e ≫ z.val := (ordinalComprehension μ).pair_reindex e z
  have h' : ((ordinalComprehension μ).pair y (B.reindex e)
      ((ordinalComprehension μ).reindex y ((ordinalComprehension μ).reindex e z))).val =
      y ≫ ((ordinalComprehension μ).reindex e z).val :=
    (ordinalComprehension μ).pair_reindex _ _
  erw [h', Category.assoc, h, ← Category.assoc, P.pair_pull hp]
  exact ((ordinalComprehension μ).pair_reindex _ _).symm

section Boundary

variable {U : SSet.{u}} {m : U ⟶ K} [Mono m] {S S' : BisimplicialSet.{u}}
    {j : S ⟶ E} {j' : S' ⟶ E'} {k : S' ⟶ S} {s : S ⟶ verticallyDiscrete.obj U}
    (w : IsPullback s j (verticallyDiscrete.map m) P.coord)
    (a : TypedBoundary j B.display.proj)

/-- First impose the prescription on the fixed subshape. The resulting
fiber is Reedy fibrant by horizontal lifting, without an extra premise. -/
noncomputable def extension (hμ : μ.IsInaccessible)
    (w : IsPullback s j (verticallyDiscrete.map m) P.coord)
    (a : TypedBoundary j B.display.proj) : RealizedTable μ μ Γ :=
  P.shapePi (B.restriction a (a.horizontal_reedy w B.display.reedy)) hμ

theorem extension_reindex (hp : IsPullback e p' p σ) (face : IsPullback k j' j e) :
    (P.extension B hμ w a).reindex σ =
      (P.pull hp).extension (B.reindex e) hμ (face.paste_horiz w)
        (a.pull face (B.display_reindex e)) := by
  have := mono_horizontal w
  unfold extension
  rw [P.shapePi_reindex _ _ hp]
  exact congrArg (fun C => (P.pull hp).shapePi C hμ)
    (B.restriction_reindex a _ face _)

/-- The specified boundary holds on all cells. -/
noncomputable def extensionSections :
    Section (ordinalSplit μ) (P.extension B hμ w a) ≃
      {b : Section (ordinalSplit μ) B // j ≫ b.val = a.val} := by
  letI := mono_horizontal w
  exact (P.shapePiSections _ hμ).symm.trans
    (B.restrictionSections a (a.horizontal_reedy w B.display.reedy))

theorem extension_boundary (t : Section (ordinalSplit μ) (P.extension B hμ w a))
    (x : T ⟶ S) :
    (x ≫ j) ≫ (P.extensionSections B hμ w a t).val.val = x ≫ a.val := by
  rw [Category.assoc, (P.extensionSections B hμ w a t).property]

private theorem apply_transport (hp : IsPullback e p' p σ) {C : RealizedTable μ μ E'}
    (h : B.reindex e = C) (t : Section (ordinalSplit μ) (P.shapePi B hμ))
    (eq : (P.shapePi B hμ).reindex σ = (P.pull hp).shapePi C hμ) :
    ((P.pull hp).shapePiSections C hμ).symm
      (((ordinalComprehension μ).reindex σ t).transport eq) =
    ((ordinalComprehension μ).reindex e ((P.shapePiSections B hμ).symm t)).transport h := by
  subst C
  exact P.shapePi_apply_reindex B hμ hp t

/-- Substitution of an extension computes by pulling the underlying
section back, including at the prescribed coordinates. -/
theorem extensionSections_reindex (hp : IsPullback e p' p σ) (face : IsPullback k j' j e)
    (t : Section (ordinalSplit μ) (P.extension B hμ w a)) :
    ((P.pull hp).extensionSections (B.reindex e) hμ (face.paste_horiz w)
      (a.pull face (B.display_reindex e))
      (((ordinalComprehension μ).reindex σ t).transport
        (P.extension_reindex B hμ w a hp face))).val =
    (ordinalComprehension μ).reindex e (P.extensionSections B hμ w a t).val := by
  let := mono_horizontal w
  let := face.mono_snd_of_mono
  let a' := a.pull face (B.display_reindex e)
  have ha := a.horizontal_reedy w B.display.reedy
  have hb := a'.horizontal_reedy (face.paste_horiz w) (B.reindex e).display.reedy
  let R := B.restriction a ha
  let eq := P.extension_reindex B hμ w a hp face
  refine Eq.trans ?_ (B.restrictionSections_reindex a ha face hb
    ((P.shapePiSections R hμ).symm t))
  exact congrArg (fun z => ((B.reindex e).restrictionSections a' hb z).val)
    (P.apply_transport R hμ hp (B.restriction_reindex a ha face hb) t eq)

end Boundary

end HorizontalShape

namespace OrdinalHierarchy

variable {n : ℕ} (H : OrdinalHierarchy μ n) (i : Fin n)
    (P : HorizontalShape μ K p) (B : RealizedTable μ μ E)
    (hμ : μ.IsInaccessible) (hi : (H.size i).IsInaccessible)
    (a : ∀ m : Degree, Cardinal.mk (K.obj m) < H.size i) (b : B.Small (H.size i))

noncomputable def shapePiName (hμ : μ.IsInaccessible) (hi : (H.size i).IsInaccessible)
    (a : ∀ m : Degree, Cardinal.mk (K.obj m) < H.size i) (b : B.Small (H.size i)) :
    H.Code Γ i :=
  H.name i (P.shapePi B hμ) (P.shapePi_small B hμ hi a b)

theorem decode_shapePiName :
    H.decode i (H.shapePiName i P B hμ hi a b) = P.shapePi B hμ :=
  H.decode_name _ (P.shapePi_small B hμ hi a b)

theorem subst_shapePiName (hp : IsPullback e p' p σ) :
    H.subst σ (H.shapePiName i P B hμ hi a b) =
      H.shapePiName i (P.pull hp) (B.reindex e) hμ hi a (b.reindex e) := by
  apply H.decode_injective
  rw [H.decode_subst, H.decode_shapePiName, H.decode_shapePiName]
  exact P.shapePi_reindex B hμ hp

theorem lift_shapePiName {j : Fin n} (le : i ≤ j) (hj : (H.size j).IsInaccessible) :
    H.lift le (H.shapePiName i P B hμ hi a b) =
      H.shapePiName j P B hμ hj (fun m => (a m).trans_le (H.mono le)) (b.mono (H.mono le)) := by
  apply H.decode_injective
  rw [H.decode_lift, H.decode_shapePiName, H.decode_shapePiName]

end OrdinalHierarchy
end RzkBridge
