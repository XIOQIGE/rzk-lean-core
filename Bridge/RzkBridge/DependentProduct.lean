import RzkBridge.PiLiftBound
import RzkBridge.DisplayGluing
import RzkBridge.ReedyClosure
import RzkBridge.ReedyLocality

/-!
# Dependent products on representables

Specialize the presheaf of pairs to the identity display over the base.
Its second map is then a section over the entire pulled-back indexing
family. The compatibility equation follows from the pullback condition.
Neither the construction nor the fiber computation requires a mono.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.DependentProduct

universe u v

variable {Γ E F T : BisimplicialSet.{u}} (p : E ⟶ Γ) (q : F ⟶ E)

noncomputable abbrev total := DisplayGluing.total p q (𝟙 Γ) (q ≫ p)

noncomputable abbrev proj : total p q ⟶ Γ := DisplayGluing.forget p q (𝟙 Γ) (q ≫ p)

/-- Fix the first map of a pair. Precisely one compatibility proof remains
for each lift of the second projection of the pullback. -/
noncomputable def pairsOver (σ : T ⟶ Γ) :
    {s : DisplayGluing.Pair p q (𝟙 Γ) (q ≫ p) T // s.a = σ} ≃
      Over q (pullback.snd σ p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b, h, _⟩, rfl⟩
    exact ⟨b, h⟩
  · intro z
    refine ⟨⟨σ, z.val, z.property, ?_⟩, rfl⟩
    rw [← Category.assoc, z.property, ← pullback.condition]
    rfl
  · rintro ⟨⟨a, b, h, _⟩, rfl⟩
    rfl
  · intro z
    rfl

/-- A cell of the product over y specifies a lift over all the simplicial
operators into y in both directions. -/
private noncomputable def fiberPairs {m n : Degree} (y : (Γ.obj m).obj n) :
    Fiber (proj p q) y ≃
      {s : DisplayGluing.Pair p q (𝟙 Γ) (q ≫ p) (bisimplex m.unop.len n.unop.len) //
        s.a = bisimplexMap y} := by
  refine Equiv.subtypeEquivRight fun s => ?_
  constructor
  · intro h
    exact (DisplayGluing.bisimplexMap_forget_apply p q (𝟙 Γ) (q ≫ p) s).symm.trans
      (congrArg bisimplexMap h)
  · intro h
    change (s.a.app m).app n (bisimplexId m.unop.len n.unop.len) = y
    rw [h]
    exact bisimplexMap_id y

noncomputable def fiberEquiv {m n : Degree} (y : (Γ.obj m).obj n) :
    Fiber (proj p q) y ≃ Over q (pullback.snd (bisimplexMap y) p) :=
  (fiberPairs p q y).trans (pairsOver p q (bisimplexMap y))

/-- Changing the probe precomposes the lift with the induced map
of pullbacks. This formula does not require any uniqueness of lifts. -/
theorem pairsOver_restrict {T' : BisimplicialSet.{u}} {σ : T ⟶ Γ} {τ : T' ⟶ Γ}
    (f : T' ⟶ T) (e : τ = f ≫ σ)
    (s : {s : DisplayGluing.Pair p q (𝟙 Γ) (q ≫ p) T // s.a = σ})
    (t : {t : DisplayGluing.Pair p q (𝟙 Γ) (q ≫ p) T' // t.a = τ})
    (h : t.val = s.val.restrict f) :
    (pairsOver p q τ t).val =
      pullback.map τ p σ p f (𝟙 E) (𝟙 Γ)
        (by rw [Category.comp_id, e]) (by simp) ≫ (pairsOver p q σ s).val := by
  have ht : t = ⟨s.val.restrict f, by rw [DisplayGluing.Pair.restrict_a, s.property, e]⟩ :=
    Subtype.ext h
  rw [ht]
  subst τ
  rcases s with ⟨⟨a, b, h, _⟩, rfl⟩
  rfl

theorem fiberEquiv_natural {m m' n n' : Degree} (α : m ⟶ m') (β : n ⟶ n')
    (y : (Γ.obj m).obj n) (z : Fiber (proj p q) y) :
    (fiberEquiv p q (mapCell Γ α β y) (mapFiber (proj p q) α β z)).val =
      pullback.map (bisimplexMap (mapCell Γ α β y)) p (bisimplexMap y) p
        (bisimplexArrow α β) (𝟙 E) (𝟙 Γ)
        (by rw [Category.comp_id, bisimplexMap_mapCell]) (by simp) ≫ (fiberEquiv p q y z).val := by
  simp only [fiberEquiv, Equiv.trans_apply]
  exact pairsOver_restrict p q (bisimplexArrow α β) (bisimplexMap_mapCell α β y)
    (fiberPairs p q y z) (fiberPairs p q (mapCell Γ α β y) (mapFiber (proj p q) α β z))
    (DisplayGluing.mapCell_total p q (𝟙 Γ) (q ≫ p) α β z.val)

/-- Shulman §5, size estimate. The pullback of the indexing family
to a representable is small, so its lifts form a small set as well. -/
theorem small {κ : Cardinal.{v}} (hκ : κ.IsInaccessible)
    (hp : HasSmallFibers p κ) (hq : HasSmallFibers q κ) : HasSmallFibers (proj p q) κ := by
  intro m n y
  rw [Cardinal.mk_congr (fiberEquiv p q y)]
  exact mk_lifts_lt_of_small_bisimplex hκ (pullback.fst (bisimplexMap y) p)
    ((hasSmallFibers_iff_bisimplex p κ).mp hp _ _ (bisimplexMap y)) q hq
    (pullback.snd (bisimplexMap y) p)

end RzkBridge.DependentProduct
