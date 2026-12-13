import RzkBridge

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

universe u

-- A relative comparison can be moved from either endpoint to the other.
example {A B E X : BisimplicialSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ X)
    (hp : IsReedyFibration p) (H : B ⊗ verticalInterval ⟶ X)
    (left right : B ⊗ verticalInterval ⟶ E) (hl : left ≫ p = H) (hr : right ≫ p = H)
    (hi : (i ▷ verticalInterval) ≫ left = (i ▷ verticalInterval) ≫ right) :
    RelativeVerticalPath i p (verticalEndpoint B 0 ≫ H)
      (verticalEndpoint B 0 ≫ left) (verticalEndpoint B 0 ≫ right) ↔
    RelativeVerticalPath i p (verticalEndpoint B 1 ≫ H)
      (verticalEndpoint B 1 ≫ left) (verticalEndpoint B 1 ≫ right) :=
  ⟨compare_vertical_lifts i hp H left right hl hr hi 0 1,
    compare_vertical_lifts i hp H left right hl hr hi 1 0⟩

private noncomputable abbrev generator := boundaryHornPushout.{0} 1 1 1
private noncomputable abbrev X := generator.pt
private noncomputable abbrev g := generatorHomotopy.{0} 1 1 1
private noncomputable abbrev B := X ⊗ verticalInterval
private noncomputable abbrev i := verticalEndpoint X 0
private noncomputable abbrev x := fst X verticalInterval

private instance : Mono i := mono_of_mono_fac (verticalEndpoint_fst X 0)

private def horizontal : (SSet.boundary.{0} 1 : SSet) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    apply (SSet.mem_boundary_iff_notMem_range _).2
    refine ⟨1, ?_⟩
    rintro ⟨v, h⟩
    have hv : v = 0 := Fin.eq_zero v
    subst v
    exact zero_ne_one h⟩

private noncomputable def boundaryVertex : (X.obj zeroDegree).obj zeroDegree :=
  (generator.inr.app zeroDegree).app zeroDegree (horizontal, SSet.stdSimplex.obj₀Equiv.symm 0)

-- The relative subobject contains a vertex and misses its copy at the other endpoint.
example : Nonempty ((X.obj zeroDegree).obj zeroDegree) ∧
    (boundaryVertex, SSet.stdSimplex.obj₀Equiv.symm 1) ∉
      Set.range ((i.app zeroDegree).app zeroDegree) := by
  refine ⟨⟨boundaryVertex⟩, ?_⟩
  rintro ⟨a, h⟩
  exact zero_ne_one (congrArg (fun s => SSet.stdSimplex.obj₀Equiv s.2) h)

private theorem reset_moves : generator.ι ≫ g.reset ≫ generator.ι ≠ generator.ι := by
  intro h
  have reset : g.reset ≫ generator.ι =
      (simplicialSpaceExternalProduct.obj (Δ[1] : SSet.{0})).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv (n := 2) |>.symm 1) : Δ[2] ⟶ Δ[2]) :=
    (generatorHomotopy_reset_ι.{0} 1 1 1).trans (by rw [hornReset_ι])
  have moved := congrArg (fun f => generator.inr ≫ f) h
  rw [reset, Functor.PushoutObjObj.inr_ι_assoc, Functor.PushoutObjObj.inr_ι] at moved
  have eq := congrArg (fun f => (f.app zeroDegree).app zeroDegree
    (horizontal, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) moved
  exact one_ne_zero (congrArg (fun a => SSet.stdSimplex.obj₀Equiv (n := 2) a.2) eq)

private noncomputable def proposed (t : GeneratorTransport g (𝟙 X)) :
    B ⊗ verticalInterval ⟶ pullback (𝟙 X) g.reset :=
  (x ▷ verticalInterval) ≫ g.second ≫ t.comparison

-- Taking the second generator leg before comparison changes the starting point.
private theorem proposed_fails (t : GeneratorTransport g (𝟙 X)) :
    verticalEndpoint B 0 ≫ proposed t ≠ x ≫ t.comparison := by
  intro h
  apply reset_moves
  have eq := congrArg (fun f => i ≫ f ≫ pullback.snd (𝟙 X) g.reset) h
  have comparison_proj : t.comparison ≫ pullback.snd (𝟙 X) g.reset = generator.ι :=
    t.comparison_snd.trans (Category.id_comp _)
  change i ≫ (verticalEndpoint B 0 ≫ proposed t) ≫ pullback.snd (𝟙 X) g.reset =
    i ≫ (x ≫ t.comparison) ≫ pullback.snd (𝟙 X) g.reset at eq
  simp only [proposed, Category.assoc, verticalEndpoint_whiskerRight_assoc, comparison_proj] at eq
  rw [← Category.assoc i x, verticalEndpoint_fst, Category.id_comp,
    ← Category.assoc (verticalEndpoint X 0) g.second, g.finish] at eq
  exact eq

-- The correction for the (1, 1, 1) generator has the prescribed endpoints,
-- projection, and stationary restriction. The proposed path fails at its start.
example : ∃ (t : GeneratorTransport g (𝟙 X)) (b : B ⟶ X)
    (h : B ⊗ verticalInterval ⟶ pullback (𝟙 X) g.reset),
    b ≫ 𝟙 X = x ∧ i ≫ b = 𝟙 X ∧
    verticalEndpoint B 0 ≫ h = x ≫ t.comparison ∧
    verticalEndpoint B 1 ≫ h = b ≫ t.comparison ∧
    h ≫ pullback.snd (𝟙 X) g.reset = fst B verticalInterval ≫ x ≫ generator.ι ∧
    (i ▷ verticalInterval) ≫ h = fst X verticalInterval ≫ i ≫ x ≫ t.comparison ∧
    verticalEndpoint B 0 ≫ proposed t ≠ x ≫ t.comparison := by
  have hp : IsReedyFibration (𝟙 X) :=
    (identityDisplay X (κ := Cardinal.aleph0) Cardinal.one_lt_aleph0).reedy
  obtain ⟨t⟩ := g.transport hp
  have hu : 𝟙 X ≫ 𝟙 X = i ≫ x := by rw [Category.id_comp, verticalEndpoint_fst]
  have hv : (x ≫ t.comparison) ≫ pullback.snd (𝟙 X) g.reset = x ≫ generator.ι := by
    rw [Category.assoc, t.comparison_snd, Category.id_comp]
  have hc : 𝟙 X ≫ t.comparison = i ≫ x ≫ t.comparison := by
    rw [Category.id_comp, ← Category.assoc i x, verticalEndpoint_fst, Category.id_comp]
  obtain ⟨b, hb, hbi, h, h₀, h₁, hq, hi⟩ :=
    t.exists_correction hp i x (𝟙 X) (x ≫ t.comparison) hu hv hc
  exact ⟨t, b, h, hb, hbi, h₀, h₁, hq, hi, proposed_fails t⟩

#print axioms RelativeVerticalPath
#print axioms compare_vertical_lifts
#print axioms RelativeVerticalPath.inPullback
#print axioms GeneratorTransport.exists_correction
