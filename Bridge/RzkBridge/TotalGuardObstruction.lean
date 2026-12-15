import RzkBridge.IntervalObstruction
import RzkBridge.DirectUniverses

/-!
# Total guards and implicit restriction introduction

A total guard with a prescribed section gives a singleton fiber at every
bisimplex. The selected ordinal coordinates retain only the singleton
table, while forgetting recovers the prescription. Over the actual
interval telescope, the two unchanged variables therefore cannot both
be valid with these selected type reads and the existing variable clause.
-/

open CategoryTheory Cardinal RzkCore Semantics
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.TotalGuardObstruction

open IntervalObstruction (L Γ A x y)
open IntervalTelescope

noncomputable section

/-- The two raw restriction types use the total guard and actual slot indices. -/
def Tx : Expr := .restrict A .top x
def Ty : Expr := .restrict A .top y

theorem first : Derivable L (.hasType Γ x Tx) :=
  IntervalObstruction.form.restrictSelf IntervalObstruction.first rfl

theorem second : Derivable L (.hasType Γ y Ty) :=
  IntervalObstruction.form.restrictSelf IntervalObstruction.second rfl

variable {μ : Cardinal.{0}} {B : BisimplicialSet.{0}} {T : RealizedTable μ μ B}

/-- On the total guard, the prescribed map is the original section. -/
def prescription (s : Section (ordinalSplit μ) T) : TypedBoundary (𝟙 B) T.display.proj :=
  ⟨s.val, s.property⟩

private theorem identity_reflects : ReflectsVertical (𝟙 B) := by
  intro m n k β z _
  exact ⟨⟨z, rfl⟩⟩

theorem prescription_reedy (s : Section (ordinalSplit μ) T) :
    IsReedyFibration (prescription s).proj :=
  (prescription s).reedy identity_reflects T.display.reedy

/-- The selected restriction with this prescription. -/
abbrev restriction (s : Section (ordinalSplit μ) T) : RealizedTable μ μ B :=
  T.restriction (prescription s) (prescription_reedy s)

private def projectionIso (s : Section (ordinalSplit μ) T) : (prescription s).total ≅ B := by
  let a := prescription s
  have inverse : a.boundary ≫ a.proj = 𝟙 B :=
    a.cartesian.w.trans (Category.id_comp _)
  exact ⟨a.proj, a.boundary,
    (a.compute (𝟙 a.total) a.proj (by rw [Category.id_comp, Category.comp_id])).symm,
    inverse⟩

private abbrev isoFiber {D : BisimplicialSet.{0}} (e : D ≅ B) {m n : Degree}
    (b : (B.obj m).obj n) : Unique (Fiber e.hom b) where
  default :=
    ⟨(e.inv.app m).app n b, congrArg (fun f : B ⟶ B => (f.app m).app n b) e.inv_hom_id⟩
  uniq z := by
    apply Subtype.ext
    have h := congrArg (fun f : D ⟶ D => (f.app m).app n z.val) e.hom_inv_id
    change (e.inv.app m).app n ((e.hom.app m).app n z.val) = z.val at h
    rw [z.property] at h
    exact h.symm

private abbrev fiberPoint (s : Section (ordinalSplit μ) T) {m n : Degree}
    (b : (B.obj m).obj n) : Fiber (prescription s).proj b :=
  (isoFiber (projectionIso s) b).default

private theorem singleton_range {D : Type} [Subsingleton D] (C : OrdinalChart μ μ D) (d : D) :
    Set.Iio C.cut = {C.label d} := by
  rw [← C.range_eq]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact congrArg C.label (Subsingleton.elim u d)
  · intro h
    exact ⟨d, h.symm⟩

private theorem singleton_coordinates {D E : Type} [Subsingleton D] [Subsingleton E]
    (C : OrdinalChart μ μ D) (F : OrdinalChart μ μ E) (d : D) (e : E) :
    C.cut = F.cut ∧ C.label d = F.label e := by
  have hC := singleton_range C d
  have hF := singleton_range F e
  have hd : C.label d ∈ Set.Iio C.cut := by rw [← C.range_eq]; exact Set.mem_range_self d
  have he : F.label e ∈ Set.Iio F.cut := by rw [← F.range_eq]; exact Set.mem_range_self e
  have eq : C.cut = F.cut := by
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      have a : F.cut ∈ Set.Iio C.cut := h
      have b : F.label e ∈ Set.Iio C.cut := lt_trans he h
      rw [hC] at a b
      exact (ne_of_lt he) (b.trans a.symm)
    · apply le_of_not_gt
      intro h
      have a : C.cut ∈ Set.Iio F.cut := h
      have b : C.label d ∈ Set.Iio F.cut := lt_trans hd h
      rw [hF] at a b
      exact (ne_of_lt hd) (b.trans a.symm)
  refine ⟨eq, ?_⟩
  have h : C.label d ∈ Set.Iio F.cut := eq ▸ hd
  rwa [hF] at h

private theorem coordinates (s t : Section (ordinalSplit μ) T) {m n : Degree}
    (b : (B.obj m).obj n) (z : Fiber (prescription s).proj b)
    (w : Fiber (prescription t).proj b) :
    ((T.restrictionCharts (prescription s)).chart b).cut =
      ((T.restrictionCharts (prescription t)).chart b).cut ∧
    ((T.restrictionCharts (prescription s)).chart b).label z =
      ((T.restrictionCharts (prescription t)).chart b).label w := by
  let : Unique (Fiber (prescription s).proj b) := isoFiber (projectionIso s) b
  let : Unique (Fiber (prescription t).proj b) := isoFiber (projectionIso t) b
  exact singleton_coordinates _ _ z w

/-- Changing a total prescription leaves the literal selected table unchanged. -/
theorem restriction_eq (s t : Section (ordinalSplit μ) T) : restriction s = restriction t := by
  apply Subtype.ext
  apply OrdinalTable.ext
  · funext m n b
    exact (coordinates s t b (fiberPoint s b) (fiberPoint t b)).1
  · funext m m' n n' α β b
    let C := T.restrictionCharts (prescription s)
    let F := T.restrictionCharts (prescription t)
    change C.graph α β b = F.graph α β b
    ext ⟨i, j⟩
    rw [C.mem_graph, F.mem_graph]
    constructor
    · rintro ⟨z, hi, hj⟩
      let w := fiberPoint t b
      exact ⟨w, ((coordinates s t b z w).2).symm.trans hi,
        ((coordinates s t (mapCell B α β b) (mapFiber _ α β z) (mapFiber _ α β w)).2).symm.trans hj⟩
    · rintro ⟨w, hi, hj⟩
      let z := fiberPoint s b
      exact ⟨z, (coordinates s t b z w).2.trans hi,
        (coordinates s t (mapCell B α β b) (mapFiber _ α β z) (mapFiber _ α β w)).2.trans hj⟩

/-- The prescribed ambient section supplies an inhabitant of its restriction. -/
def introduced (s : Section (ordinalSplit μ) T) : Section (ordinalSplit μ) (restriction s) :=
  (T.restrictionSections (prescription s) (prescription_reedy s)).symm
    ⟨s, Category.id_comp _⟩

/-- Forgetting any section of the selected table recovers the prescription. -/
theorem forget_section (s : Section (ordinalSplit μ) T) (z : Section (ordinalSplit μ) (restriction s)) :
    ((ordinalComprehension μ).mapSection (T.restrictionForget (prescription s)
      (prescription_reedy s)) z) = s := by
  change (T.restrictionSections (prescription s) (prescription_reedy s) z).val = s
  apply Subtype.ext
  exact (Category.id_comp _).symm.trans
    ((T.restrictionSections (prescription s) (prescription_reedy s) z).property)

/-- The selected table has exactly one section, before or after changing prescriptions. -/
theorem section_unique (s : Section (ordinalSplit μ) T)
    (z w : Section (ordinalSplit μ) (restriction s)) : z = w := by
  apply (T.restrictionSections (prescription s) (prescription_reedy s)).injective
  apply Subtype.ext
  exact (forget_section s z).trans (forget_section s w).symm

variable (K : OrdinalHierarchy μ 3)

abbrev selectedContext : InterpretedContext (ordinalSplit μ) :=
  ⟨context K, IntervalObstruction.telescope K⟩

/-- Test the two actual ambient slots after assigning distinct Boolean values. -/
theorem older_ne_newest : older K ≠ newest K := by
  intro h
  have eq := congrArg
    (fun z => ((ordinalComprehension μ).reindex (assign K false true) z).transport
      (lookupTy_assign K false true)) h
  rw [older_assign, newest_assign] at eq
  have colors : SelectedBool.color HorizontalEnds.H false = SelectedBool.color HorizontalEnds.H true :=
    (SelectedBool.value_read K 0 _ false).symm.trans
      ((congrArg (fun z => z.val ≫ SelectedBool.read K 0 HorizontalEnds.H) eq).trans
        (SelectedBool.value_read K 0 _ true))
  let vertex : (HorizontalEnds.H.obj zeroDegree).obj zeroDegree :=
    (HorizontalEnds.ends.app zeroDegree).app zeroDegree false
  exact Bool.false_ne_true
    (congrArg (fun f => (f.app zeroDegree).app zeroDegree vertex) colors)

private theorem encode_transport {M : SplitComprehensionCat} {P : Comprehension M}
    (V : SectionValues P) {X : M.Ctx} {D E : M.Ty X} (e : D = E) (z : Section M D) :
    V.encode (z.transport e) = V.encode z := by
  cases e
  rfl

/-- One partial interpretation with these context and type reads cannot validate both
unchanged-variable introductions, regardless of its faithful section values. -/
theorem incompatible (I : PartialInterpretation (Direct.ordinary μ) L)
    (cmp : I.comprehension = ordinalComprehension μ)
    (hc : I.interpCtx Γ = some (selectedContext K))
    (hx : I.interpType Γ (selectedContext K) Tx = some (restriction (older K)))
    (hy : I.interpType Γ (selectedContext K) Ty = some (restriction (newest K))) :
    ¬ (I.Valid (.hasType Γ x Tx) ∧ I.Valid (.hasType Γ y Ty)) := by
  rintro ⟨vx, vy⟩
  obtain ⟨Gx, X, ctxX, typeX, sx, dx⟩ := I.section_of_valid vx
  obtain ⟨Gy, Y, ctxY, typeY, sy, dy⟩ := I.section_of_valid vy
  have eqX := Option.some.inj (ctxX.1.symm.trans hc)
  have eqY := Option.some.inj (ctxY.1.symm.trans hc)
  subst Gx
  subst Gy
  have readX := Option.some.inj (typeX.symm.trans hx)
  have readY := Option.some.inj (typeY.symm.trans hy)
  subst X
  subst Y
  change I.values.read (IntervalObstruction.telescope K) 1 = some (I.values.encode sx) at dx
  change I.values.read (IntervalObstruction.telescope K) 0 = some (I.values.encode sy) at dy
  unfold SectionValues.read at dx dy
  have lookupX : (IntervalObstruction.telescope K).lookup I.comprehension 1 =
      some ⟨lookupTy K, older K⟩ := by
    rw [cmp]
    exact IntervalObstruction.lookup_x K
  have lookupY : (IntervalObstruction.telescope K).lookup I.comprehension 0 =
      some ⟨lookupTy K, newest K⟩ := by
    rw [cmp]
    exact IntervalObstruction.lookup_y K
  rw [lookupX] at dx
  rw [lookupY] at dy
  have valueX : I.values.encode (older K) = I.values.encode sx := Option.some.inj dx
  have valueY : I.values.encode (newest K) = I.values.encode sy := Option.some.inj dy
  have same : I.values.encode sx = I.values.encode sy := by
    let eq := restriction_eq (older K) (newest K)
    have hs := section_unique (newest K) (sx.transport eq) sy
    exact (encode_transport I.values eq sx).symm.trans
      (congrArg (fun z : Section (ordinalSplit μ) (restriction (newest K)) =>
        I.values.encode z) hs)
  exact older_ne_newest K (I.values.faithful (valueX.trans (same.trans valueY.symm)))

end

end RzkBridge.TotalGuardObstruction
