import RzkBridge.OrdinalCharts

/-!
# Ordinal charts from embedded ranges

Enumerating the range of an embedding gives charts that agree under changes
of domain coordinates which preserve the embedded values.
-/

namespace RzkBridge.OrdinalChart

universe u

variable {μ : Cardinal.{u}} {T S : Type u}

private noncomputable def enumerate (A : Set μ.ord.ToType) (small : Cardinal.mk A < μ) :
    OrdinalChart μ μ A :=
  OrdinalChart.ofEquiv le_rfl small
    (Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk A))))

/-- Enumerate the embedded range in the common ordinal and transport the chart to the domain. -/
noncomputable def ofRange (f : T ↪ μ.ord.ToType) (small : Cardinal.mk T < μ) :
    OrdinalChart μ μ T :=
  (enumerate (Set.range f) (Cardinal.mk_range_le.trans_lt small)).comap
    (Equiv.ofInjective f f.injective)

private theorem enumerate_comap_eq {A B : Set μ.ord.ToType} (h : A = B)
    (smallA : Cardinal.mk A < μ) (smallB : Cardinal.mk B < μ)
    (eA : S ≃ A) (eB : S ≃ B) (he : ∀ s, (eA s).val = (eB s).val) :
    (enumerate A smallA).comap eA = (enumerate B smallB).comap eB := by
  subst B
  have eq : eA = eB := Equiv.ext fun s => Subtype.ext (he s)
  subst eB
  rfl

/-- A domain equivalence preserving embedded values preserves the range chart. -/
theorem ofRange_comap (f : T ↪ μ.ord.ToType) (small : Cardinal.mk T < μ) (e : S ≃ T)
    (g : S ↪ μ.ord.ToType) (small' : Cardinal.mk S < μ) (h : ∀ s, f (e s) = g s) :
    (ofRange f small).comap e = ofRange g small' := by
  have range_eq : Set.range f = Set.range g :=
    (e.surjective.range_comp f).symm.trans (congrArg Set.range (funext h))
  exact enumerate_comap_eq range_eq (Cardinal.mk_range_le.trans_lt small)
    (Cardinal.mk_range_le.trans_lt small') (e.trans (Equiv.ofInjective f f.injective))
    (Equiv.ofInjective g g.injective) h

end RzkBridge.OrdinalChart
