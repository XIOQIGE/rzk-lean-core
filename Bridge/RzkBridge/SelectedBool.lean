import RzkBridge.OrdinalRestrictionTerms
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

/-!
# A two-point family in the selected hierarchy

The cartesian square of the decoded name identifies its projection
with the product projection over any base. No inaccessible bound is
needed for the finite fibers.
-/

open CategoryTheory Limits Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.SelectedBool

noncomputable section

variable {μ : Cardinal.{0}} {n : ℕ} (L : OrdinalHierarchy μ n) (i : Fin n)
  {B D : BisimplicialSet.{0}}

private def pointFiber {m k : Degree} (x : (pointContext.{0}.obj m).obj k) :
    Fiber (pointContextIsTerminal.from (constantDiscrete Bool)) x ≃ Bool := by
  have : Subsingleton ((pointContext.{0}.obj m).obj k) := by
    change Subsingleton PUnit
    infer_instance
  exact ⟨Subtype.val, fun b => ⟨b, Subsingleton.elim _ _⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩

private def pointDisplay (h : ℵ₀ ≤ μ) : SmallReedyDisplay pointContext μ where
  total := constantDiscrete Bool
  proj := pointContextIsTerminal.from _
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small x := by
    rw [Cardinal.lift_id, Cardinal.lift_id, mk_congr (pointFiber x), mk_bool]
    exact ofNat_lt_aleph0.trans_le h

def family : OrdinalFamily μ (constantDiscrete Bool) :=
  let A := pointDisplay ((L.infinite i).trans (L.le i))
  OrdinalFamily.ofCharts A (A.ordinalCharts le_rfl)

theorem small (B : BisimplicialSet.{0}) : ((family L i).U B).Small (L.size i) := by
  intro m k x
  let e := (fiberEquiv ((family L i).cartesian B) x).trans (pointFiber _)
  rw [Cardinal.lift_id, Cardinal.lift_id, mk_congr e, mk_bool]
  exact ofNat_lt_aleph0.trans_le (L.infinite i)

def code (B : BisimplicialSet.{0}) : L.Code B i :=
  L.name i ((family L i).U B) (small L i B)

abbrev decoded (B : BisimplicialSet.{0}) := L.decode i (code L i B)

theorem comparison (B : BisimplicialSet.{0}) : decoded L i B = (family L i).U B :=
  L.decode_name _ (small L i B)

theorem subst_code (g : D ⟶ B) : L.subst g (code L i B) = code L i D := by
  apply L.decode_injective
  rw [L.decode_subst]
  change (decoded L i B).reindex g = decoded L i D
  rw [comparison, comparison]
  exact (family L i).stable g

theorem decoded_small (B : BisimplicialSet.{0}) : (decoded L i B).Small (L.size i) := by
  rw [comparison]
  exact small L i B

def read (B : BisimplicialSet.{0}) :
    (decoded L i B).display.total ⟶ constantDiscrete Bool :=
  Semantics.changeSource (M := ordinalSplit μ) (comparison L i B).symm ((family L i).map B)

private theorem cartesian_of_eq {A : RealizedTable μ μ B} (e : A = (family L i).U B) :
    IsPullback (Semantics.changeSource (M := ordinalSplit μ) e.symm ((family L i).map B))
      A.display.proj (pointContextIsTerminal.from (constantDiscrete Bool))
      (pointContextIsTerminal.from B) := by
  subst A
  exact (family L i).cartesian B

theorem cartesian (B : BisimplicialSet.{0}) :
    IsPullback (read L i B) (decoded L i B).display.proj
      (pointContextIsTerminal.from (constantDiscrete Bool)) (pointContextIsTerminal.from B) :=
  cartesian_of_eq L i (comparison L i B)

def color (B : BisimplicialSet.{0}) (u : Bool) : B ⟶ constantDiscrete Bool :=
  pointContextIsTerminal.from B ≫
    (Functor.const Degree).map ((Functor.const Degree).map (↾fun (_ : PUnit) => u))

@[reassoc] theorem color_comp (g : D ⟶ B) (u : Bool) : g ≫ color B u = color D u := by
  unfold color
  rw [← Category.assoc, pointContextIsTerminal.hom_ext (g ≫ _) (pointContextIsTerminal.from D)]

def value (B : BisimplicialSet.{0}) (u : Bool) :
    Semantics.Section (ordinalSplit μ) (decoded L i B) :=
  let h := cartesian L i B
  ⟨h.lift (color B u) (𝟙 B) (pointContextIsTerminal.hom_ext _ _), h.lift_snd _ _ _⟩

theorem value_read (B : BisimplicialSet.{0}) (u : Bool) :
    (value L i B u).val ≫ read L i B = color B u :=
  (cartesian L i B).lift_fst _ _ _

end

end RzkBridge.SelectedBool
