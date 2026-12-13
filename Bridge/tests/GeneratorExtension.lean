import RzkBridge

open CategoryTheory Limits MonoidalCategory Opposite
open Cardinal LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

noncomputable section

private abbrev κ := Cardinal.aleph0.{0}
private abbrev μ := Order.succ κ

private theorem ambientBound : κ ≤ μ := (Order.lt_succ _).le

private abbrev generator := boundaryHornPushout.{0} 1 1 1
private abbrev j := generator.ι
private abbrev X := generator.pt
private abbrev Y := bisimplex.{0} 1 2

private theorem hj : reedyGeneratingTrivialCofibrations j :=
  MorphismProperty.ofHoms.mk (⟨1, 1, 1⟩ : ℕ × (k : ℕ) × Fin (k + 2))

private abbrev walkingIso := coherentNerve.obj SSet.coherentIso.{0}
private abbrev p : X ⨯ walkingIso ⟶ X := prod.fst

private def productFiber {m n : Degree} (x : (X.obj m).obj n) :
    Fiber p x ≃ (walkingIso.obj m).obj n := by
  let G := bidegree.{0} m n
  let pb := (IsPullback.of_hasBinaryProduct' X walkingIso).map G
  let hT := IsTerminal.isTerminalObj G _ (terminalIsTerminal (C := BisimplicialSet.{0}))
  refine Equiv.ofBijective (fun e => G.map (prod.snd : X ⨯ walkingIso ⟶ walkingIso) e.val) ⟨?_, ?_⟩
  · intro e e' h
    exact Subtype.ext (Types.ext_of_isPullback pb (e.property.trans e'.property.symm) h)
  · intro y
    have hxy : G.map (terminal.from X) x = G.map (terminal.from walkingIso) y := by
      let : Unique (G.obj (⊤_ BisimplicialSet.{0})) := Types.isTerminalEquivUnique _ hT
      exact Subsingleton.elim _ _
    obtain ⟨z, hz, hy⟩ := Types.exists_of_isPullback pb x y hxy
    exact ⟨⟨z, hz⟩, hy⟩

-- A bisimplex in the coherent walking isomorphism assigns a Boolean to each vertex.
private def fiberVertices (m n : SimplexCategory) :
    (walkingIso.obj (op m)).obj (op n) ≃ ((Fin (m.len + 1) × Fin (n.len + 1)) → Bool) := by
  let w := SSet.stdSimplex.{0}.obj m ⊗ ordinalGroupoidNerve.{0}.obj n
  let e : w _⦋0⦌ ≃ Fin (m.len + 1) × Fin (n.len + 1) :=
    SSet.stdSimplex.obj₀Equiv.prodCongr
      (Codiscrete.equivFunctorToCodiscrete.symm.trans
        ((Equiv.funUnique (Fin 1) (ULift.{0} (Fin (n.len + 1)))).trans Equiv.ulift))
  exact (coherentNerveSimplexEquiv _ m n).trans
    ((SSet.coherentIso.homEquivVertices w).trans (Equiv.arrowCongr e WalkingIso.equivBool))

private def display : SmallReedyDisplay X κ where
  total := X ⨯ walkingIso
  proj := p
  reedy := isReedyFibration_of_isPullback (IsPullback.of_hasBinaryProduct' X walkingIso).flip
    ((isReedyFibrant_iff_of_isTerminal (terminal.from walkingIso) terminalIsTerminal).1
      (coherentNerve_isReedyFibrant_of_quasicategory _))
  small {m n} x := by
    rw [lift_id, lift_id, mk_congr ((productFiber x).trans (fiberVertices m.unop n.unop))]
    exact mk_lt_aleph0

private def oldSection : X ⟶ display.total := by
  letI : PreservesLimits coherentNerve.{0} := coherentNerveAdjunction.rightAdjoint_preservesLimits
  let hT := IsTerminal.isTerminalObj coherentNerve.{0} _ (terminalIsTerminal (C := SSet.{0}))
  exact prod.lift (𝟙 X) (hT.from X ≫ coherentNerve.map (SSet.const SSet.coherentIso.x₀))

private theorem oldSection_proj : oldSection ≫ display.proj = 𝟙 X := by
  unfold oldSection
  exact prod.lift_fst _ _

-- The comparison, section lift and fiber bound refer to one extension.
private theorem walkingIsoExtension :
    ∃ (A : SmallReedyDisplay Y κ) (a : display.total ⟶ A.total) (s : Y ⟶ A.total),
      IsPullback a display.proj A.proj j ∧
        j ≫ s = oldSection ≫ a ∧ s ≫ A.proj = 𝟙 Y ∧ HasSmallFibers A.proj κ := by
  obtain ⟨A, a, ha⟩ := extendsSmallReedyDisplays (κ := κ) le_rfl j hj display
  let sq : CommSq (oldSection ≫ a) j A.proj (𝟙 Y) := ⟨by
    rw [Category.assoc, ha.w, ← Category.assoc, oldSection_proj, Category.id_comp,
      Category.comp_id]⟩
  have h := ((isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp A.proj).mp A.reedy) j hj
  let : sq.HasLift := h.sq_hasLift sq
  exact ⟨A, a, sq.lift, ha, sq.fac_left, sq.fac_right, A.small⟩

-- The identity display over the same codomain cannot restrict to the walking isomorphism.
private theorem rejectsIdentity : ¬ ∃ a : display.total ⟶ Y, IsPullback a display.proj (𝟙 Y) j := by
  rintro ⟨a, ha⟩
  let horizontal : (SSet.boundary.{0} 1 : SSet) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
      apply (SSet.mem_boundary_iff_notMem_range _).2
      refine ⟨1, ?_⟩
      rintro ⟨v, h⟩
      have hv : v = 0 := Fin.eq_zero v
      subst v
      exact zero_ne_one h⟩
  let x := (generator.inr.app (op ⦋0⦌)).app (op ⦋0⦌)
    (horizontal, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))
  let e := (productFiber x).trans (fiberVertices ⦋0⦌ ⦋0⦌)
  let r := fiberEquiv ha x
  have h (f g : Fin 1 × Fin 1 → Bool) : f = g := by
    apply e.symm.injective
    apply r.injective
    apply Subtype.ext
    exact (r (e.symm f)).property.trans (r (e.symm g)).property.symm
  exact Bool.false_ne_true (congrFun (h (fun _ => false) (fun _ => true)) (0, 0))

private abbrev table :=
  RealizedTable.ofCharts display (display.ordinalCharts ambientBound)

-- Fibrancy of the ordinal codes extends the selected table on the same generator.
private theorem walkingIsoCode :
    ∃ g : Y ⟶ ordinalCodes κ μ, j ≫ g = table.code ∧
      ∃ a : display.total ⟶ (decodeOrdinal g).display.total,
        IsPullback a display.proj (decodeOrdinal g).display.proj j := by
  have fibrant := ordinalCodes_fibrant le_rfl ambientBound
  obtain ⟨g, hg⟩ := (isReedyFibrant_iff_extends _).mp fibrant j hj table.code
  obtain ⟨a, ha⟩ := (display.ordinalCharts ambientBound).classifies
  obtain ⟨b, hb⟩ := decodeOrdinal_isPullback g
  rw [← hg] at ha
  exact ⟨g, hg, _, ha.of_right' hb⟩

#print axioms extendsSmallReedyDisplays
#print axioms ordinalCodes_fibrant
#print axioms walkingIsoExtension
#print axioms rejectsIdentity
#print axioms walkingIsoCode
