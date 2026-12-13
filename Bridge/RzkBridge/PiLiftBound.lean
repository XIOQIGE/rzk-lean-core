module

public import RzkBridge.ReedyClosure
public import RzkBridge.BisimplexLiftBound

/-!
# The number of lifts over a bisimplex

All the cells of a representable bisimplicial set form a countable type.
Regularity bounds the cells of a small display over it and the total space
of possible lift values. A lift is determined by its graph in that total
space, whose powerset is small by the strong limit property (Shulman, §5).
-/

section

open CategoryTheory Cardinal Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u v

variable {κ : Cardinal.{v}} {D E X : BisimplicialSet.{u}} {m n : ℕ}

private abbrev Cells (D : BisimplicialSet.{u}) := Σ a b : Degree, (D.obj a).obj b

private theorem countable_bisimplex_cells (m n : ℕ) : Countable (Cells (bisimplex.{u} m n)) := by
  have degrees : Function.Surjective (fun a : ℕ => op ⦋a⦌) :=
    fun a => ⟨a.unop.len, rfl⟩
  let : Countable Degree := degrees.countable
  let (a b : Degree) : Countable (((bisimplex.{u} m n).obj a).obj b) := by
    change Countable (((Δ[m] : SSet.{u}).obj a) × ((Δ[n] : SSet.{u}).obj b))
    exact (Equiv.prodCongr SSet.stdSimplex.objEquiv SSet.stdSimplex.objEquiv).injective.countable
  unfold Cells
  infer_instance

private theorem mk_sigma_lt (hκ : κ.IsRegular) {I : Type u} {F : I → Type u}
    (hI : lift.{v} #I < lift.{u} κ) (hF : ∀ z, lift.{v} #(F z) < lift.{u} κ) :
    lift.{v} #(Σ z, F z) < lift.{u} κ := by
  rw [mk_sigma, lift_sum]
  apply sum_lt_lift_of_isRegular hκ.lift
  · simpa only [lift_umax] using hI
  · exact hF

private theorem mk_cells_lt (hκ : κ.IsInaccessible) (i : D ⟶ bisimplex m n)
    (hi : HasSmallFibers i κ) : lift.{v} #(Cells D) < lift.{u} κ := by
  let I := Cells (bisimplex.{u} m n)
  let F : I → Type u := fun z => Fiber i z.2.2
  let embed : Cells D → Σ z, F z := fun ⟨a, b, d⟩ =>
    ⟨⟨a, b, (i.app a).app b d⟩, ⟨d, rfl⟩⟩
  let recover : (Σ z, F z) → Cells D := fun ⟨⟨a, b, _⟩, d⟩ => ⟨a, b, d.val⟩
  have inverse : Function.LeftInverse recover embed := by
    rintro ⟨a, b, d⟩
    rfl
  let : Countable I := countable_bisimplex_cells m n
  have hI : lift.{v} #I < lift.{u} κ := by
    exact (lift_le_aleph0.mpr mk_le_aleph0).trans_lt (aleph0_lt_lift.mpr hκ.aleph0_lt)
  exact (lift_le.mpr (mk_le_of_injective inverse.injective)).trans_lt
    (mk_sigma_lt hκ.isRegular hI fun z => hi z.2.2)

/-- For a small display over a bisimplex, all lifts of a prescribed map
through another small display are bounded by the same inaccessible cardinal. -/
public theorem mk_lifts_lt_of_small_bisimplex (hκ : κ.IsInaccessible)
    (i : D ⟶ bisimplex m n) (hi : HasSmallFibers i κ)
    (p : E ⟶ X) (hp : HasSmallFibers p κ) (x : D ⟶ X) :
    Cardinal.lift.{v} (Cardinal.mk {h : D ⟶ E // h ≫ p = x}) < Cardinal.lift.{u} κ := by
  let baseCell (z : Cells D) := (x.app z.1).app z.2.1 z.2.2
  let F : Cells D → Type u := fun z => Fiber p (baseCell z)
  let eval (h : {h : D ⟶ E // h ≫ p = x}) (z : Cells D) : F z :=
    ⟨(h.val.app z.1).app z.2.1 z.2.2,
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app h.property _) _) z.2.2⟩
  let graph (h : {h : D ⟶ E // h ≫ p = x}) : Set (Σ z, F z) :=
    {y | eval h y.1 = y.2}
  have graph_injective : Function.Injective graph := by
    intro h g he
    apply Subtype.ext
    ext a b d
    let z : Cells D := ⟨a, b, d⟩
    have hz : (⟨z, eval h z⟩ : Σ z, F z) ∈ graph h := rfl
    rw [he] at hz
    exact congrArg Subtype.val (show eval g z = eval h z from hz).symm
  have htotal : lift.{v} #(Σ z, F z) < lift.{u} κ :=
    mk_sigma_lt hκ.isRegular (mk_cells_lt hκ i hi) fun z => hp (baseCell z)
  obtain ⟨μ, hμ, hμeq⟩ := lt_lift_iff.mp htotal
  refine (lift_le.mpr (mk_le_of_injective graph_injective)).trans_lt ?_
  rw [mk_set, lift_two_power, ← hμeq, ← lift_two_power]
  exact lift_lt.mpr (hκ.isStrongPrelimit hμ)

end RzkBridge
end
