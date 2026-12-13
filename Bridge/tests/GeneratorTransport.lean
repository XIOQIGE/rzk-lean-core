import RzkBridge.GeneratorTransport

open CategoryTheory Limits MonoidalCategory Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

private noncomputable abbrev square := boundaryHornPushout.{0}

private noncomputable abbrev J := (square 1 1 1).ι

-- The boundary of the horizontal 1-simplex contains vertex zero.
private def horizontal : (SSet.boundary.{0} 1 : SSet) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    apply (SSet.mem_boundary_iff_notMem_range _).2
    refine ⟨1, ?_⟩
    rintro ⟨v, h⟩
    have hv : v = 0 := Fin.eq_zero v
    subst v
    exact zero_ne_one h⟩

private abbrev resetY :=
  (simplicialSpaceExternalProduct.obj (Δ[1] : SSet.{0})).map
    (SSet.const (SSet.stdSimplex.obj₀Equiv (n := 2) |>.symm 1) : Δ[2] ⟶ Δ[2])

-- On this boundary leg the reset sends the vertical vertex 0 to 1.
private theorem moves :
    (square 1 1 1).inr ≫ J ≫ resetY ≠ (square 1 1 1).inr ≫ J := by
  rw [Functor.PushoutObjObj.inr_ι_assoc, Functor.PushoutObjObj.inr_ι]
  intro h
  have eq := congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌)
    (horizontal, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) h
  have v := congrArg (fun x => SSet.stdSimplex.obj₀Equiv (n := 2) x.2) eq
  exact one_ne_zero v

private theorem identityReedy (X : BisimplicialSet.{0}) :
    IsReedyFibration (𝟙 X) := by
  rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
  intro A B i _
  infer_instance

-- Both outer 1-horns with empty horizontal boundary.
example (i : Fin 2) : ∃ g : GeneratorHomotopy (square 0 0 i).ι,
    Nonempty (GeneratorTransport g (𝟙 _)) := by
  have gen : reedyGeneratingTrivialCofibrations (square 0 0 i).ι :=
    MorphismProperty.ofHoms.mk (⟨0, 0, i⟩ : ℕ × (k : ℕ) × Fin (k + 2))
  exact exists_generatorTransport gen (identityReedy _)

private noncomputable abbrev zigzag : GeneratorHomotopy J := generatorHomotopy 1 1 1

private theorem reset_moves : J ≫ zigzag.reset ≠ 𝟙 _ := by
  intro fixed
  apply moves
  have reset : zigzag.reset ≫ J = resetY := by
    exact (generatorHomotopy_reset_ι.{0} 1 1 1).trans (by rw [hornReset_ι])
  rw [← reset, ← Category.assoc J, fixed, Category.id_comp]

-- For the identity fibration even the lifted transport has to move a point.
example : ∃ t : GeneratorTransport zigzag (𝟙 _), t.endpoint ≠ 𝟙 _ := by
  obtain ⟨t⟩ := zigzag.transport (identityReedy _)
  refine ⟨t, fun fixed => reset_moves ?_⟩
  simpa only [fixed, Category.id_comp] using t.endpoint_proj.symm

-- Also transport a product projection with the walking isomorphism in its fiber.
private abbrev interval := ordinalGroupoidNerve.{0}.obj ⦋1⦌
private abbrev fiber := coherentNerve.obj interval

private theorem fibrant : IsReedyFibrant fiber := by
  let : SSet.Quasicategory interval := by
    change SSet.Quasicategory (nerve (Codiscrete (ULift.{0} (Fin 2))))
    infer_instance
  exact coherentNerve_isReedyFibrant_of_quasicategory _

private noncomputable abbrev base := (square 1 1 1).pt
private noncomputable abbrev p : base ⨯ fiber ⟶ base := Limits.prod.fst

example : ∃ a b : (base ⨯ fiber) ⊗ verticalInterval ⟶ base ⨯ fiber,
    verticalEndpoint _ 0 ≫ a = 𝟙 _ ∧
    verticalEndpoint _ 1 ≫ a = verticalEndpoint _ 1 ≫ b ∧
    a ≫ p = (p ▷ verticalInterval) ≫ zigzag.first ∧
    b ≫ p = (p ▷ verticalInterval) ≫ zigzag.second ∧
    (verticalEndpoint _ 0 ≫ b) ≫ p = p ≫ J ≫ zigzag.reset ∧
    ∃ c : base ⨯ fiber ⟶ pullback p zigzag.reset,
      c ≫ pullback.fst p zigzag.reset = verticalEndpoint _ 0 ≫ b ∧
      c ≫ pullback.snd p zigzag.reset = p ≫ J := by
  have hp : IsReedyFibration p :=
    isReedyFibration_of_isPullback (IsPullback.of_hasBinaryProduct' base fiber).flip
      ((isReedyFibrant_iff_of_isTerminal (terminal.from fiber) terminalIsTerminal).1 fibrant)
  obtain ⟨t⟩ := zigzag.transport hp
  exact ⟨t.first, t.second, t.start, t.meet, t.first_proj, t.second_proj, t.endpoint_proj,
    t.comparison, t.comparison_fst, t.comparison_snd⟩

#print axioms hornReset
#print axioms hornHomotopy_one
#print axioms generatorHomotopy
#print axioms generatorHomotopy_reset_ι
#print axioms exteriorVerticalHomotopy_app_apply
#print axioms generatorHomotopy_first_ι
#print axioms generatorHomotopy_second_ι
#print axioms exists_generatorHomotopy
#print axioms GeneratorHomotopy.transport
#print axioms GeneratorTransport.endpoint_proj
#print axioms GeneratorTransport.comparison_fst
#print axioms GeneratorTransport.comparison_snd
#print axioms exists_generatorTransport
#print axioms SmallReedyDisplay.exists_preliminaryTransport
