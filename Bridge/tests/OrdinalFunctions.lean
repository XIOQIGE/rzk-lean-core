import RzkBridge.OrdinalSections
import RzkBridge.ReedyLifting
import RzkBridge.OrdinalFunctions
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0})

private abbrev Γ := constantDiscrete Bool
private abbrev Δ := pointContext.{0}

private def endpoint (b : Bool) : Δ ⟶ Γ := discrete.map (↾fun (_ : PUnit) => b)
private abbrev σ := endpoint true

private theorem endpoints_ne : endpoint true ≠ endpoint false := by
  intro e
  exact Bool.noConfusion (congrArg (fun f : Δ ⟶ Γ => (f.app zeroDegree).app zeroDegree PUnit.unit) e)

variable {μ : Cardinal.{0}} (hμ : μ.IsInaccessible)

private abbrev boolDisplay : SmallReedyDisplay Δ μ where
  total := Γ
  proj := pointContextIsTerminal.from _
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small := by
    intro m n x
    have : Finite (Fiber (pointContextIsTerminal.from Γ) x) := by
      change Finite {b : Bool // _}
      infer_instance
    simpa only [Cardinal.lift_id] using
      (Cardinal.lt_aleph0_of_finite (Fiber (pointContextIsTerminal.from Γ) x)).trans hμ.aleph0_lt

private def bools : OrdinalFamily μ Γ :=
  OrdinalFamily.ofCharts (boolDisplay hμ) ((boolDisplay hμ).ordinalCharts le_rfl)

private abbrev M := ordinalSplit μ
private abbrev P := ordinalComprehension μ
private abbrev A := (bools hμ).U Γ
private abbrev B := (bools hμ).U (A hμ).display.total
private abbrev A' := (A hμ).reindex σ
private abbrev square := (P (μ := μ)).square σ (A hμ)
private abbrev B' := (B hμ).reindex (square hμ).map

-- Read the input Boolean. With k constant false, this instead gives a constant body.
private def boolBody (k : Γ ⟶ Γ) : Semantics.Section M (B hμ) :=
  ((bools hμ).sections (A hμ).display.total).symm ((bools hμ).map Γ ≫ k)

private def arg : Semantics.Section M (A hμ) := ((bools hμ).sections Γ).symm (𝟙 _)

private def arg' : Semantics.Section M (A' hμ) := (P (μ := μ)).reindex σ (arg hμ)

private def readBool {T : BisimplicialSet.{0}} {C : RealizedTable μ μ T}
    (s : Semantics.Section M C) (e : C = (bools hμ).U T) : T ⟶ Γ :=
  (bools hμ).sections T (s.transport e)

private theorem readBool_reindex {T S : BisimplicialSet.{0}} {C : RealizedTable μ μ T}
    (g : S ⟶ T) (s : Semantics.Section M C) (e : C = (bools hμ).U T)
    (e' : C.reindex g = (bools hμ).U S) :
    readBool hμ ((P (μ := μ)).reindex g s) e' = g ≫ readBool hμ s e := by
  cases e
  exact (bools hμ).sections_reindex g s

section Laws

variable (D : Semantics.DependentProducts (ordinalComprehension μ))

private abbrev abstractBool (k : Γ ⟶ Γ) : Semantics.Section M (D.form (A hμ) (B hμ)) :=
  D.intro (boolBody hμ k)

private def substituted (k : Γ ⟶ Γ) : Semantics.Section M (D.form (A' hμ) (B' hμ)) :=
  ((P (μ := μ)).reindex σ (abstractBool hμ D k)).transport (D.form_reindex σ (A hμ) (B hμ))

private theorem applyBool (k : Γ ⟶ Γ) :
    readBool hμ (D.apply (abstractBool hμ D k) (arg hμ)) ((bools hμ).stable (arg hμ).val) = k := by
  rw [D.beta]
  calc
    _ = (arg hμ).val ≫ readBool hμ (boolBody hμ k) rfl := readBool_reindex hμ _ _ rfl _
    _ = k := by
      have argValue : (arg hμ).val ≫ (bools hμ).map Γ = 𝟙 _ :=
        ((bools hμ).sections Γ).apply_symm_apply _
      change (arg hμ).val ≫ ((bools hμ).sections (A hμ).display.total) (boolBody hμ k) = k
      rw [boolBody, Equiv.apply_symm_apply, ← Category.assoc, argValue, Category.id_comp]

private theorem applyBool' (k : Γ ⟶ Γ)
    (e : (B' hμ).reindex (arg' hμ).val = (bools hμ).U Δ) :
    readBool hμ (D.apply (substituted hμ D k) (arg' hμ)) e = σ ≫ k := by
  let read (s : Semantics.Section M ((B' hμ).reindex (arg' hμ).val)) := readBool hμ s e
  refine (congrArg read (D.apply_reindex σ (abstractBool hμ D k) (arg hμ))).symm.trans ?_
  let s := D.apply (abstractBool hμ D k) (arg hμ)
  let inst := (P (μ := μ)).instantiate_reindex σ (B hμ) (arg hμ)
  exact (congrArg ((bools hμ).sections Δ)
    (Semantics.Section.transport_trans inst e ((P (μ := μ)).reindex σ s))).trans
      ((readBool_reindex hμ σ s ((bools hμ).stable (arg hμ).val) (inst.trans e)).trans
        (congrArg (σ ≫ ·) (applyBool hμ D k)))

end Laws

private def products : Semantics.DependentProducts (ordinalComprehension μ) :=
  ordinalDependentProducts hμ

example (k : Γ ⟶ Γ) :
    (abstractBool hμ (products hμ) k).val =
      (DependentProduct.currySection (A hμ).display.proj (B hμ).display.proj (boolBody hμ k)).val ≫
        (A hμ).piComparison (B hμ) hμ :=
  (A hμ).piSections_val (B hμ) hμ (boolBody hμ k)

example (k : Γ ⟶ Γ) :
    substituted hμ (products hμ) k =
      (products hμ).intro ((P (μ := μ)).reindex (square hμ).map (boolBody hμ k)) :=
  (products hμ).intro_reindex σ (boolBody hμ k)

example (k : Γ ⟶ Γ) :
    (products hμ).intro ((products hμ).body (substituted hμ (products hμ) k)) =
      substituted hμ (products hμ) k :=
  (products hμ).intro_body _

private abbrev wrong : Γ ⟶ Γ := discrete.map (↾fun (_ : Bool) => false)

-- Before and after substitution, application of the varying body disagrees with the constant one.
example :
    readBool hμ ((products hμ).apply (abstractBool hμ (products hμ) (𝟙 Γ)) (arg hμ))
      ((bools hμ).stable (arg hμ).val) ≠
    readBool hμ ((products hμ).apply (abstractBool hμ (products hμ) wrong) (arg hμ))
      ((bools hμ).stable (arg hμ).val) := by
  rw [applyBool, applyBool]
  intro eq
  exact endpoints_ne (congrArg (σ ≫ ·) eq)

private theorem resultStable : (B' hμ).reindex (arg' hμ).val = (bools hμ).U Δ :=
  (congrArg (fun C : RealizedTable μ μ (A' hμ).display.total => C.reindex (arg' hμ).val)
    ((bools hμ).stable (square hμ).map)).trans ((bools hμ).stable (arg' hμ).val)

example :
    let result (k : Γ ⟶ Γ) := readBool hμ
      ((products hμ).apply (substituted hμ (products hμ) k) (arg' hμ)) (resultStable hμ)
    result (𝟙 Γ) = endpoint true ∧ result wrong = endpoint false ∧ result (𝟙 Γ) ≠ result wrong := by
  dsimp only
  rw [applyBool', applyBool', Category.comp_id]
  exact ⟨rfl, rfl, endpoints_ne⟩

section Codes

variable {n : ℕ} (H : OrdinalHierarchy μ n) {i j : Fin n}
  (hi : (H.size i).IsInaccessible) (hj : (H.size j).IsInaccessible) (le : i ≤ j)
  (a : (A hμ).Small (H.size i)) (b : (B hμ).Small (H.size i))

-- Lifting and then taking the true vertex gives the higher name of
-- the reindexed families. Decoding it recovers the actual function type.
example :
    H.subst σ (H.lift le (H.piName i (A hμ) (B hμ) hμ hi a b)) =
      H.piName j (A' hμ) (B' hμ) hμ hj
        (RealizedTable.Small.reindex (a.mono (H.mono le)) σ)
        (RealizedTable.Small.reindex (b.mono (H.mono le)) (square hμ).map) := by
  rw [H.lift_piName _ _ _ _ _ _ _ le hj]
  exact H.subst_piName _ _ _ _ _ _ _ _

example :
    H.decode j (H.subst σ (H.lift le (H.piName i (A hμ) (B hμ) hμ hi a b))) =
      (products hμ).form (A' hμ) (B' hμ) := by
  rw [H.decode_subst, H.decode_lift, H.decode_piName]
  exact (products hμ).form_reindex σ (A hμ) (B hμ)

end Codes

#print axioms ordinalDependentProducts
#print axioms RealizedTable.piComparison_reindex
#print axioms RealizedTable.piSections
#print axioms RealizedTable.piSections_reindex
