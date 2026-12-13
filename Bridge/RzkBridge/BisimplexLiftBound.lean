module

public import RzkBridge.ReedyLifting
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Basic.Finite.Sigma

/-!
# The number of lifts on a subobject of a bisimplex

A map out of a subobject of an exterior product of standard simplices is
determined by its values in the finite rectangle bounded by their degrees.
Thus the lifts of a fixed map inject into a finite product of fibers.
-/

section

open CategoryTheory Limits Opposite Cardinal
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u v

variable {κ : Cardinal.{v}} {D E X : BisimplicialSet.{u}} {m n : ℕ}

private theorem finite_product_lt {bound : Cardinal.{max u v}} (hbound : ℵ₀ ≤ bound)
    {ι : Type u} [Finite ι] (F : ι → Type u)
    (h : ∀ i, lift.{v} #(F i) < bound) : lift.{v} #(∀ i, F i) < bound := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [mk_pi, lift_prod, prod_eq_of_fintype, lift_id']
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one_lt_aleph0.trans_le hbound
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_lt_of_lt hbound (h i) ih

-- Restrict to the image of the simplex operator and recover it using the split epimorphism.
private theorem factor_simplex {a : Degree} (x : (Δ[m] : SSet.{u}).obj a) :
    ∃ (d : Fin (m + 1)) (f : a ⟶ op ⦋d.val⦌) (g : op ⦋d.val⦌ ⟶ a),
      (Δ[m] : SSet.{u}).map g ((Δ[m] : SSet.{u}).map f x) = x := by
  let α := SSet.stdSimplex.objEquiv x
  let e := factorThruImage α
  have := isSplitEpi_of_epi e
  refine ⟨⟨(image α).len, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono (image.ι α))⟩,
    (section_ e).op, e.op, ?_⟩
  rw [SSet.stdSimplex.map_apply, SSet.stdSimplex.map_apply, Equiv.apply_symm_apply]
  change SSet.stdSimplex.objEquiv.symm (e ≫ section_ e ≫ α) = x
  have fac : section_ e ≫ α = image.ι α := by
    exact (congrArg (section_ e ≫ ·) (image.fac α).symm).trans (IsSplitEpi.id_assoc e _)
  rw [fac, show e ≫ image.ι α = α from image.fac α]
  exact Equiv.symm_apply_apply _ _

private theorem ext_of_rectangle (i : D ⟶ bisimplex m n) [Mono i] {f g : D ⟶ E}
    (h : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)) (x : D _⦋a.val⦌ _⦋b.val⦌),
      (f.app (op ⦋a.val⦌)).app (op ⦋b.val⦌) x =
        (g.app (op ⦋a.val⦌)).app (op ⦋b.val⦌) x) :
    f = g := by
  ext a b x
  let y := (i.app a).app b x
  obtain ⟨a', j, k, hj⟩ := factor_simplex (m := m) (a := a) y.1
  obtain ⟨b', l, r, hl⟩ := factor_simplex (m := n) (a := b) y.2
  -- The composite recovers the image in the bisimplex, so it also recovers `x`.
  have recover : mapCell D k r (mapCell D j l x) = x := by
    apply injective_of_mono ((i.app a).app b)
    rw [mapCell_natural, mapCell_natural]
    exact Prod.ext hj hl
  change (f.app a).app b x = (g.app a).app b x
  rw [← recover, mapCell_natural, mapCell_natural g, h a' b']

private theorem finite_rectangle (i : D ⟶ bisimplex m n) [Mono i] :
    Finite (Σ a : Fin (m + 1), Σ b : Fin (n + 1), D _⦋a.val⦌ _⦋b.val⦌) := by
  let cellFinite (a b : Degree) : Finite ((D.obj a).obj b) := by
    let : Finite (((bisimplex.{u} m n).obj a).obj b) := by
      change Finite (((Δ[m] : SSet.{u}).obj a) × ((Δ[n] : SSet.{u}).obj b))
      exact Finite.of_injective _
        (Equiv.prodCongr SSet.stdSimplex.objEquiv SSet.stdSimplex.objEquiv).injective
    exact Finite.of_injective _ (injective_of_mono ((i.app a).app b))
  let (a : Fin (m + 1)) (b : Fin (n + 1)) : Finite (D _⦋a.val⦌ _⦋b.val⦌) :=
    cellFinite _ _
  infer_instance

/-- Over a subobject of a bisimplex, an infinite bound on all projection
fibers is also a strict bound on the lifts of a prescribed base map. -/
public theorem mk_lifts_lt_of_mono_bisimplex (hκ : ℵ₀ ≤ κ) (i : D ⟶ bisimplex m n) [Mono i]
    (p : E ⟶ X) (hp : HasSmallFibers p κ) (x : D ⟶ X) :
    Cardinal.lift.{v} (Cardinal.mk {h : D ⟶ E // h ≫ p = x}) < Cardinal.lift.{u} κ := by
  let I := Σ a : Fin (m + 1), Σ b : Fin (n + 1), D _⦋a.val⦌ _⦋b.val⦌
  have : Finite I := finite_rectangle i
  let baseCell (z : I) := (x.app (op ⦋z.1.val⦌)).app (op ⦋z.2.1.val⦌) z.2.2
  let F : I → Type u := fun z => Fiber p (baseCell z)
  let eval : {h : D ⟶ E // h ≫ p = x} → ∀ z, F z := fun h z =>
    ⟨(h.val.app (op ⦋z.1.val⦌)).app (op ⦋z.2.1.val⦌) z.2.2,
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h.property _) _) z.2.2⟩
  have eval_injective : Function.Injective eval := by
    intro h g he
    exact Subtype.ext (ext_of_rectangle i fun a b y =>
      congrArg Subtype.val (congrFun he ⟨a, b, y⟩))
  exact (lift_le.mpr (mk_le_of_injective eval_injective)).trans_lt
    (finite_product_lt (aleph0_le_lift.mpr hκ) F fun z => hp (baseCell z))

/-- The lifts into a small Reedy display over a generator's domain are small
on its pullback along any bisimplex of the codomain. -/
public theorem mk_lifts_lt_of_reedyGeneratingTrivialCofibrations {Y : BisimplicialSet.{u}}
    (hκ : ℵ₀ ≤ κ) {j : X ⟶ Y} (hj : reedyGeneratingTrivialCofibrations j)
    (A : SmallReedyDisplay X κ) (y : bisimplex m n ⟶ Y) :
    Cardinal.lift.{v} (Cardinal.mk {h : pullback y j ⟶ A.total // h ≫ A.proj = pullback.snd y j}) <
      Cardinal.lift.{u} κ := by
  let : Mono j := mono_of_reedyGeneratingTrivialCofibrations hj
  exact mk_lifts_lt_of_mono_bisimplex hκ (pullback.fst y j) A.proj A.small (pullback.snd y j)

end RzkBridge
end
