import RzkBridge.C1MovingGuard
import RzkBridge.HorizontalEnds

open CategoryTheory Limits Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift hom_ext)
open LeanFormalizations.CompleteSegalSpaces RzkBridge C1Guard
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev vertical : SSet.{0} ⥤ BisimplicialSet.{0} := Functor.const Degree
private abbrev constant : Type ⥤ SSet.{0} := Functor.const Degree
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev T := vertical.obj interval
private abbrev L := vertical.obj ((SSet.horn 1 0 : SSet.{0}))
private abbrev h := vertical.map (SSet.horn.{0} 1 0).ι

private theorem hornTest : ColumnAnodyne h := fun _ => SSet.anodyneExtensions.horn_ι 0

private theorem productSquare {A B D : SSet.{0}} (f : A ⟶ B) :
    IsPullback (f ▷ D) (fst A D) (fst B D) f := by
  apply IsPullback.of_isLimit' ⟨CartesianMonoidalCategory.whiskerRight_fst f D⟩
  refine PullbackCone.IsLimit.mk _
    (fun s => lift s.snd (s.fst ≫ snd B D)) ?_ ?_ ?_
  · intro s
    apply hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, s.condition]
    · simp
  · intro s
    exact CartesianMonoidalCategory.lift_fst _ _
  · intro s g e₁ e₂
    apply hom_ext
    · simpa only [CartesianMonoidalCategory.lift_fst] using e₂
    · rw [CartesianMonoidalCategory.lift_snd, ← e₁, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd]

private theorem goodProjection (D : SSet.{0}) : Good (vertical.map (fst interval D)) := by
  intro L N U V h f a b v i target test hh m
  let front := productSquare (D := D) (f.app m)
  let back := productSquare (D := D) ((h ≫ f).app m)
  let frontIso := (target.app m).flip.isoIsPullback _ _ front
  let backIso := ((test.paste_vert target).app m).flip.isoIsPullback _ _ back
  let e : Arrow.mk (i.app m) ≅ Arrow.mk ((h.app m) ▷ D) := by
    refine Arrow.isoMk backIso frontIso ?_
    change backIso.hom ≫ (h.app m ▷ D) = i.app m ≫ frontIso.hom
    apply hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, IsPullback.isoIsPullback_hom_snd,
        Category.assoc (i.app m), IsPullback.isoIsPullback_hom_snd]
      exact NatTrans.congr_app test.w m
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
      have hf := (target.app m).flip.isoIsPullback_hom_fst _ _ front
      have hb := ((test.paste_vert target).app m).flip.isoIsPullback_hom_fst _ _ back
      have hf' : frontIso.hom ≫ snd (N.obj m) D = v.app m ≫ snd interval D := by
        rw [← CartesianMonoidalCategory.whiskerRight_snd (f.app m) D,
          ← Category.assoc, hf]
        rfl
      have hb' : backIso.hom ≫ snd (L.obj m) D = (i ≫ v).app m ≫ snd interval D := by
        rw [← CartesianMonoidalCategory.whiskerRight_snd ((h ≫ f).app m) D,
          ← Category.assoc, hb]
        rfl
      rw [hb', Category.assoc (i.app m), hf', ← Category.assoc]
      rfl
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff e).2 ((hh m).whiskerRight D)

namespace Moving

-- The boundary is the graph of the base coordinate on three labels in
-- a family whose ambient vertical coordinates are allowed to differ.
private abbrev labels := constant.obj (Fin 3)
private abbrev X₀ := interval ⊗ (interval ⊗ labels)
private abbrev K₀ := interval ⊗ labels
private abbrev X := vertical.obj X₀
private abbrev K := vertical.obj K₀
private abbrev p := vertical.map (fst interval (interval ⊗ labels))
private abbrev j₀ : K₀ ⟶ X₀ := lift (fst interval labels) (𝟙 K₀)
private abbrev j := vertical.map j₀

private theorem j_over : j ≫ p = vertical.map (fst interval labels) := by
  rw [← Functor.map_comp, CartesianMonoidalCategory.lift_fst]

private instance : Mono j₀ := by
  have w : j₀ ≫ snd interval K₀ = 𝟙 K₀ := CartesianMonoidalCategory.lift_snd _ _
  exact mono_of_mono_fac w

private instance : Mono j := inferInstanceAs (Mono (vertical.map j₀))

private theorem p_good : Good p := goodProjection _
private theorem k_good : Good (j ≫ p) := by
  rw [j_over]
  exact goodProjection _

-- The projection has distinct sections, obtained by choosing different
-- labels. The inclusion misses the end of a vertical edge it meets.
private def label (a : Fin 3) : interval ⟶ labels where
  app _ := ↾fun _ => a
  naturality := by intros; rfl

private abbrev zero := op ⦋0⦌
private abbrev one := op ⦋1⦌
private abbrev v₀ : interval.obj zero := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev v₁ : interval.obj zero := SSet.stdSimplex.obj₀Equiv.symm 1
private abbrev edge : interval.obj one := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

example : ¬ Mono p := by
  intro mono
  let u : T ⟶ X := vertical.map (lift (𝟙 interval) (lift (𝟙 interval) (label 0)))
  let v : T ⟶ X := vertical.map (lift (𝟙 interval) (lift (𝟙 interval) (label 1)))
  have eq : u = v := (cancel_mono p).mp (by
    change vertical.map _ ≫ vertical.map _ = vertical.map _ ≫ vertical.map _
    simp only [← Functor.map_comp, CartesianMonoidalCategory.lift_fst])
  exact (by decide : (0 : Fin 3) ≠ 1)
    (congrArg (fun g : T ⟶ X => ((g.app zero).app zero v₀).2.2) eq)

example : ¬ ReflectsVertical j := by
  intro reflect
  let β := (SimplexCategory.δ (1 : Fin 2)).op
  let point : (X.obj zero).obj one :=
    (edge, (SSet.stdSimplex.const 1 (0 : Fin 2) one, (1 : Fin 3)))
  have hit : Nonempty (Fiber j ((X.obj zero).map β point)) := by
    refine ⟨⟨(v₀, (1 : Fin 3)), ?_⟩⟩
    change (v₀, (v₀, (1 : Fin 3))) =
      (interval.map β edge, (interval.map β (SSet.stdSimplex.const 1 0 one), (1 : Fin 3)))
    apply Prod.ext
    · apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
    · apply Prod.ext
      · apply SSet.stdSimplex.obj₀Equiv.injective
        rfl
      · rfl
  obtain ⟨⟨u, hu⟩⟩ := reflect β point hit
  have eq : edge = SSet.stdSimplex.const 1 (0 : Fin 2) one :=
    (congrArg Prod.fst hu).symm.trans (congrArg (fun x => x.2.1) hu)
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun simplex : interval.obj one => simplex 1) eq)

private def patchLabel (i : Fin 2) : Bool ⟶ Fin 3 :=
  ↾fun b => if b then i.succ else i.castSucc

private instance (i : Fin 2) : Mono (patchLabel i) := (mono_iff_injective _).2 (by
  intro a b
  fin_cases i <;> cases a <;> cases b <;> decide)

private abbrev piece := vertical.obj (interval ⊗ constant.obj Bool)

private abbrev patchMap (i : Fin 2) : piece ⟶ K :=
  vertical.map (interval ◁ constant.map (patchLabel i))

private def patches : OrderedPatchCover K 2 where
  Piece _ := piece
  inc := patchMap
  mono i := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro m
    apply (NatTrans.mono_iff_mono_app _).2
    intro n
    apply (mono_iff_injective _).2
    intro a b w
    change interval.obj n × Bool at a b
    change (a.1, (patchLabel i) a.2) = (b.1, (patchLabel i) b.2) at w
    exact Prod.ext (congrArg (fun t : interval.obj n × Fin 3 => t.1) w)
      (injective_of_mono (patchLabel i) (congrArg (fun t : interval.obj n × Fin 3 => t.2) w))
  covers := by
    intro m n x
    change interval.obj n × Fin 3 at x
    obtain ⟨t, d⟩ := x
    fin_cases d
    · exact ⟨0, ⟨⟨(t, false), rfl⟩⟩⟩
    · exact ⟨0, ⟨⟨(t, true), rfl⟩⟩⟩
    · exact ⟨1, ⟨⟨(t, true), rfl⟩⟩⟩

private abbrev colors := constant.obj Bool
private abbrev E := vertical.obj (X₀ ⊗ colors)
private abbrev q : E ⟶ X := vertical.map (fst X₀ colors)

private def color : X₀ ⟶ colors where
  app n := ↾fun (x : interval.obj n × (interval.obj n × Fin 3)) => x.2.2 == 1
  naturality := by intros; rfl

private def sectionMap : SmallReedyDisplay.Over q (𝟙 X) :=
  ⟨vertical.map (lift (𝟙 X₀) color), by
    rw [← Functor.map_comp, CartesianMonoidalCategory.lift_fst]
    exact CategoryTheory.Functor.map_id vertical X₀⟩

private def values : patches.Values j q := fun i =>
  ⟨patches.inc i ≫ j ≫ sectionMap.val, by
    simp only [Category.assoc, sectionMap.property, Category.comp_id]⟩

private theorem matchValues : patches.Matches values := by
  intro i k
  change pullback.fst _ _ ≫ patches.inc i ≫ j ≫ sectionMap.val =
    pullback.snd _ _ ≫ patches.inc k ≫ j ≫ sectionMap.val
  rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc]

private abbrev prescription := patches.glue values matchValues

private theorem ag : prescription.Agrees sectionMap := by
  apply (patches.glue_agrees_iff values matchValues sectionMap).2
  intro i D u v w
  change u ≫ sectionMap.val = v ≫ patches.inc i ≫ j ≫ sectionMap.val
  rw [Category.comp_id] at w
  rw [w, Category.assoc, Category.assoc]

private abbrev constrained : SmallReedyDisplay.Over prescription.proj (𝟙 X) :=
  (prescription.sections (𝟙 X)).symm ⟨sectionMap, ag⟩

-- The parameter test is the vertical horn over T itself. Its two totals
-- are L × (Δ[1] × Fin 3) and X.
private abbrev i := vertical.map ((SSet.horn.{0} 1 0).ι ▷ (interval ⊗ labels))
private abbrev l := vertical.map (fst (SSet.horn.{0} 1 0 : SSet.{0}) (interval ⊗ labels))
private theorem testSquare : IsPullback l i h p := (productSquare _).flip.map vertical

example : ColumnAnodyne (relativeInclusion prescription i (𝟙 X)) :=
  C1MovingGuard.relativeInclusion_anodyne prescription p_good k_good
    (IsPullback.of_id_snd (f := p)).flip testSquare hornTest

-- Change the parameter to the constant-zero simplex. The ambient test
-- totals are shared, with their maps to the original family composed with s.
private abbrev σ₀ : interval ⟶ interval := SSet.const v₀
private abbrev D := interval ⊗ labels
private abbrev s : X ⟶ X := vertical.map (σ₀ ▷ D)
private abbrev σ : T ⟶ T := vertical.map σ₀
private theorem parameter : IsPullback s p p σ := (productSquare σ₀).map vertical
private abbrev k := pullback.fst j s
private abbrev j' := pullback.snd j s
private abbrev face := IsPullback.of_hasPullback j s
private abbrev e := pullback.fst q s
private abbrev q' := pullback.snd q s
private abbrev display := IsPullback.of_hasPullback q s

example : ColumnAnodyne (relativeInclusion (prescription.pull face display) i (𝟙 X)) :=
  C1MovingGuard.relativeInclusion_reindex prescription p_good k_good parameter face display
    (IsPullback.of_id_snd (f := p)).flip testSquare hornTest

private def oldSolution : SmallReedyDisplay.Over prescription.proj (𝟙 X ≫ s) :=
  ⟨s ≫ constrained.val, by simp only [Category.assoc, constrained.property,
    Category.comp_id, Category.id_comp]⟩

private abbrev newSolution :=
  (sectionsOfPullback (prescription.pull_cartesian face display) (𝟙 X)).symm oldSolution

private def newPartial : SmallReedyDisplay.Over (prescription.pull face display).proj (i ≫ 𝟙 X) :=
  ⟨i ≫ newSolution.val, by rw [Category.assoc, newSolution.property]⟩

private theorem lifted : (relativeTest (prescription.pull face display) newPartial).HasLift := by
  apply (relativeTest_hasLift_iff _ _).2
  exact CommSq.HasLift.mk' ⟨newSolution.val, rfl, newSolution.property⟩

example :
    (relativeTest prescription (C1MovingGuard.transportSection prescription face display
      newPartial)).HasLift :=
  (C1MovingGuard.relativeTest_pull_hasLift_iff prescription face display newPartial).mp lifted

-- The new tuple at label 1 belongs to both pulled pieces.
private def oldSlot (i : Fin 2) (b : Bool) : T ⟶ patches.Piece i := vertical.map (lift σ₀
  { app := fun _ => ↾fun _ => b
    naturality := by intros; rfl })

private abbrev tuple₀ : T ⟶ K := vertical.map (lift σ₀ (label 1))
private abbrev tupleX : T ⟶ X :=
  vertical.map (lift (𝟙 interval) (lift σ₀ (label 1)))
private theorem tupleSquare : tuple₀ ≫ j = tupleX ≫ s := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private abbrev tuple := face.lift tuple₀ tupleX tupleSquare
private abbrev pulled := patches.pull k
private abbrev pulledValues := patches.pullValues values face display

private def slot (i : Fin 2) (b : Bool) (w : oldSlot i b ≫ patches.inc i = tuple₀) :
    T ⟶ pulled.Piece i :=
  (patches.pieceSquare k i).lift (oldSlot i b) tuple (by rw [w, face.lift_fst])

private theorem slot_inc (i : Fin 2) (b : Bool) (w : oldSlot i b ≫ patches.inc i = tuple₀) :
    slot i b w ≫ pulled.inc i = tuple :=
  (patches.pieceSquare k i).lift_snd _ _ _

private abbrev first := slot 0 true rfl
private abbrev second := slot 1 false rfl

example :
    tuple ≫ (prescription.pull face display).val = first ≫ (pulledValues 0).val ∧
    tuple ≫ (prescription.pull face display).val = second ≫ (pulledValues 1).val ∧
    (((tuple ≫ (prescription.pull face display).val ≫ e).app zero).app zero v₁).2 = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [patches.pull_glue values matchValues face display, ← slot_inc 0 true rfl,
      Category.assoc, pulled.glue_inc]
  · rw [patches.pull_glue values matchValues face display, ← slot_inc 1 false rfl,
      Category.assoc, pulled.glue_inc]
  · rw [prescription.pull_val, ← Category.assoc, face.lift_fst]
    have read := patches.glue_inc values matchValues (0 : Fin 2)
    change patches.inc 0 ≫ prescription.val = patches.inc 0 ≫ j ≫ sectionMap.val at read
    have eq : tuple₀ ≫ prescription.val = oldSlot 0 true ≫ patches.inc 0 ≫ j ≫ sectionMap.val := by
      rw [← read, ← Category.assoc]
      rfl
    rw [eq]
    rfl

end Moving

example : ColumnAnodyne (relativeInclusion
    (⟨HorizontalEnds.ends, Category.comp_id _⟩ : TypedBoundary HorizontalEnds.ends (𝟙 _))
    h (pointContextIsTerminal.from T ≫ HorizontalEnds.left ≫ HorizontalEnds.ends)) :=
  C1MovingGuard.ambient _ (good_horizontal (k := HorizontalEnds.inclusion) HorizontalEnds.horizontalSquare) _ hornTest

#print axioms C1MovingGuard.anodyne_of_comp
#print axioms C1MovingGuard.relativeInclusion_anodyne
#print axioms C1MovingGuard.ambient
#print axioms C1MovingGuard.transportSection
#print axioms C1MovingGuard.testFaceIso
#print axioms C1MovingGuard.relativeInclusion_pull_legs
#print axioms C1MovingGuard.prescribedMap_pull
#print axioms C1MovingGuard.relativeTest_pull_hasLift_iff
#print axioms C1MovingGuard.relativeInclusion_reindex
