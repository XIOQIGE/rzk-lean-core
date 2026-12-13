import RzkBridge.HorizontalFace
import RzkBridge.TypedBoundary
import RzkBridge.ReedyLifting

/-!
# Relative Reedy lifting with a prescribed value on a horizontal face

A bisimplex which meets the face at a cell outside its horizontal
boundary lies entirely in the face. Thus a generator either has its
lift prescribed everywhere, or already contains every cell where the
constraint matters.
-/

open CategoryTheory Limits Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u v

variable {S Γ E L D : BisimplicialSet.{u}} {j : S ⟶ Γ}

namespace ReflectsVertical

private theorem inside (hj : ReflectsVertical j) {m n p k : ℕ} (y : bisimplex m n ⟶ Γ)
    (h : ⦋p⦌ ⟶ ⦋m⦌) [Epi h] (v : ⦋k⦌ ⟶ ⦋n⦌)
    (e : Nonempty (Fiber j ((y.app (op ⦋p⦌)).app (op ⦋k⦌)
      (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v)))) :
    ∃ x : bisimplex m n ⟶ S, x ≫ j = y := by
  let a : ((bisimplex.{u} m n).obj (op ⦋p⦌)).obj (op ⦋k⦌) :=
    (SSet.stdSimplex.objEquiv.symm h, SSet.stdSimplex.objEquiv.symm v)
  have := isSplitEpi_of_epi h
  let top := bisimplexId.{u} m n
  have eq : ((bisimplex m n).map (section_ h).op).app (op ⦋k⦌) a =
      ((bisimplex m n).obj (op ⦋m⦌)).map v.op top := by
    change (SSet.stdSimplex.objEquiv.{u}.symm (section_ h ≫ h),
      SSet.stdSimplex.objEquiv.{u}.symm v) =
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), SSet.stdSimplex.objEquiv.symm (v ≫ 𝟙 ⦋n⦌))
    rw [IsSplitEpi.id, Category.comp_id]
  have ey := ConcreteCategory.congr_hom
    (NatTrans.congr_app (y.naturality (section_ h).op) (op ⦋k⦌)) a
  change (y.app _).app _ (((bisimplex m n).map (section_ h).op).app _ a) =
    (Γ.map (section_ h).op).app _ ((y.app _).app _ a) at ey
  rw [eq] at ey
  obtain ⟨w⟩ := e
  have hv : Nonempty (Fiber j ((Γ.obj (op ⦋m⦌)).map v.op ((y.app _).app _ top))) := by
    refine ⟨⟨(S.map (section_ h).op).app _ w.val, ?_⟩⟩
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (j.naturality (section_ h).op) _) w.val).trans
        ((congrArg ((Γ.map (section_ h).op).app _ ·) w.property).trans
          (ey.symm.trans (ConcreteCategory.congr_hom ((y.app _).naturality v.op) top)))
  obtain ⟨z⟩ := hj v.op _ hv
  refine ⟨bisimplexMap z.val, ?_⟩
  rw [← bisimplexMap_natural, z.property]
  exact (congrArg bisimplexMap (bisimplexEquiv_apply y).symm).trans
    ((bisimplexEquiv _ _ _).symm_apply_apply y)

/-- If the whole base test does not factor through the face, then
every cell of the test hitting the face already belongs to the generator. -/
theorem generator (hj : ReflectsVertical j) {l : L ⟶ D}
    (hl : reedyGeneratingTrivialCofibrations l) (y : D ⟶ Γ) :
    (∃ x : D ⟶ S, x ≫ j = y) ∨
      ∀ ⦃p k : Degree⦄ (a : (D.obj p).obj k),
        Nonempty (Fiber j ((y.app p).app k a)) → Nonempty (Fiber l a) := by
  classical
  rcases hl with ⟨⟨m, n, i⟩⟩
  apply or_iff_not_imp_left.mpr
  intro outside p k a e
  let P := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
    (SSet.boundary.{u} m).ι (SSet.horn.{u} (n + 1) i).ι
  change ((bisimplex m (n + 1)).obj p).obj k at a
  have hb : a.1 ∈ (SSet.boundary m).obj p := by
    by_contra no
    have surj : Epi (SSet.stdSimplex.objEquiv a.1) := by
      apply SimplexCategory.epi_iff_surjective.mpr
      intro b
      by_contra miss
      exact no ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨b, miss⟩)
    apply outside
    apply hj.inside y (SSet.stdSimplex.objEquiv a.1) (SSet.stdSimplex.objEquiv a.2)
    simpa only [Equiv.symm_apply_apply] using! e
  let b : (((simplicialSpaceExternalProduct.obj (SSet.boundary m : SSet.{u})).obj
      Δ[n + 1]).obj p).obj k := (⟨a.1, hb⟩, a.2)
  exact ⟨⟨(P.inr.app p).app k b,
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app P.inr_ι p) k) b⟩⟩

end ReflectsVertical

namespace TypedBoundary

variable {q : E ⟶ Γ} (a : TypedBoundary j q)

/-- Agreement on the generating domain suffices whenever every cell
above the face is in that domain. -/
private theorem agrees_of_domain [Mono j] {l : L ⟶ D} {y : D ⟶ Γ}
    (covered : ∀ ⦃p k : Degree⦄ (d : (D.obj p).obj k),
      Nonempty (Fiber j ((y.app p).app k d)) → Nonempty (Fiber l d))
    (u : L ⟶ a.total) (z : SmallReedyDisplay.Over q y)
    (hu : l ≫ z.val = u ≫ a.forget) : a.Agrees z := by
  intro T i x h
  ext p k t
  let d := (i.app p).app k t
  let s := (x.app p).app k t
  have e : (y.app p).app k d = (j.app p).app k s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h p) k) t
  obtain ⟨b⟩ := covered d ⟨⟨s, e.symm⟩⟩
  have w : bisimplexMap b.val ≫ u ≫ a.proj = bisimplexMap s ≫ j := by
    change bisimplexMap b.val ≫ u ≫ a.forget ≫ q = _
    rw [← Category.assoc u, ← hu, Category.assoc l, z.property, ← Category.assoc,
      ← bisimplexMap_natural, b.property, ← bisimplexMap_natural, e, bisimplexMap_natural]
  have ha := a.underlying_agrees (σ := u ≫ a.proj) ⟨u, rfl⟩ (bisimplexMap b.val)
    (bisimplexMap s) w
  change bisimplexMap b.val ≫ u ≫ a.forget = bisimplexMap s ≫ a.val at ha
  rw [← hu, ← Category.assoc, ← bisimplexMap_natural, b.property,
    ← bisimplexMap_natural, ← bisimplexMap_natural] at ha
  exact (bisimplexEquiv _ _ E).symm.injective ha

theorem reedy [Mono j] (hj : ReflectsVertical j) (hq : IsReedyFibration q) :
    IsReedyFibration a.proj := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
  intro L D l hl
  refine ⟨fun {u y} sq => ?_⟩
  rcases hj.generator hl y with ⟨x, hx⟩ | covered
  · refine CommSq.HasLift.mk' ⟨x ≫ a.boundary, ?_, ?_⟩
    · rw [← Category.assoc]
      exact (a.compute u (l ≫ x) (by rw [sq.w, Category.assoc, hx])).symm
    · rw [Category.assoc, a.cartesian.w, Category.id_comp, hx]
  · let test : CommSq (u ≫ a.forget) l q y := ⟨(Category.assoc _ _ _).trans sq.w⟩
    let : test.HasLift :=
      ((isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp q).mp hq l hl).sq_hasLift test
    let z : SmallReedyDisplay.Over q y := ⟨test.lift, test.fac_right⟩
    have hz := a.agrees_of_domain covered u z test.fac_left
    let f := (a.sections y).symm ⟨z, hz⟩
    have hf : a.underlying f = z := congrArg Subtype.val ((a.sections y).apply_symm_apply ⟨z, hz⟩)
    refine CommSq.HasLift.mk' ⟨f.val, ?_, f.property⟩
    apply (cancel_mono a.forget).mp
    rw [Category.assoc, show f.val ≫ a.forget = test.lift from congrArg Subtype.val hf,
      test.fac_left]

theorem horizontal_reedy {U K : SSet.{u}} {i : U ⟶ K} [Mono i]
    {s : S ⟶ verticallyDiscrete.obj U} {g : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback s j (verticallyDiscrete.map i) g) (hq : IsReedyFibration q) :
    IsReedyFibration a.proj := by
  have := mono_horizontal h
  exact a.reedy (ReflectsVertical.horizontal h) hq

/-- The restriction inherits the original bound, including at singular sizes. -/
noncomputable def horizontalDisplay {U K : SSet.{u}} {i : U ⟶ K} [Mono i]
    {s : S ⟶ verticallyDiscrete.obj U} {g : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback s j (verticallyDiscrete.map i) g)
    {κ : Cardinal.{v}} (hq : IsReedyFibration q) (small : HasSmallFibers q κ) :
    SmallReedyDisplay Γ κ where
  total := a.total
  proj := a.proj
  reedy := a.horizontal_reedy h hq
  small := a.small small

end TypedBoundary

end RzkBridge
