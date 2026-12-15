module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

@[expose] public section

/-!
# C1 left actions in the spaces instance

The contexts are simplicial sets and bisimplicial sets, with the horizontal
index first. We use the uncurried presentation of bisimplicial sets.
The four letters act by precomposition, including on substitutions.

Source: directed-type-theory at `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`,
C1 judgments (specification `8c97f8ab716bc372`), T §§1, 4 and 7, and J3 §1.
The operations here are on contexts and raw dependent tables. Model structure
compatibility of the left actions with acyclic monomorphisms and the right
modal type operations require further proofs.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.C1Actions

universe u

inductive Mode where
  | flat
  | directed

/-- The horizontal index is the first component in directed mode. -/
abbrev Index : Mode → Type
  | .flat => SimplexCategoryᵒᵖ
  | .directed => SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

instance (m : Mode) : Category.{0} (Index m) :=
  match m with
  | .flat => inferInstanceAs (Category SimplexCategoryᵒᵖ)
  | .directed => inferInstanceAs (Category (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ))

/-- Neither kind of context is required to be fibrant. -/
abbrev Context (m : Mode) := Index m ⥤ Type u

/-- Directed contexts use the same bisimplicial sets as the Bridge. -/
def directedContexts :
    LeanFormalizations.CompleteSegalSpaces.BisimplicialSet.{u} ≌ Context.{u} .directed :=
  Functor.currying

/-- The display condition lives on comprehension projections. In directed
mode we check it in the Bridge's curried presentation. -/
def displays : (m : Mode) → MorphismProperty (Context.{u} m)
  | .flat => fibrations SSet
  | .directed => fun {_ _} f =>
    LeanFormalizations.CompleteSegalSpaces.IsReedyFibration (directedContexts.inverse.map f)

instance displaysBaseChange (m : Mode) : (displays.{u} m).IsStableUnderBaseChange := by
  cases m with
  | flat => exact inferInstanceAs SSet.modelCategoryQuillen.J.rlp.IsStableUnderBaseChange
  | directed =>
    constructor
    intro _ _ _ _ _ _ _ _ sq hg
    exact LeanFormalizations.CompleteSegalSpaces.isReedyFibration_of_isPullback
      (sq.map directedContexts.inverse) hg

-- At concrete modes the index category reduces before instance search.
-- Register the two specializations at their reduced types as well.
instance flatDisplaysBaseChange : (displays.{u} .flat).IsStableUnderBaseChange :=
  displaysBaseChange .flat

instance directedDisplaysBaseChange : (displays.{u} .directed).IsStableUnderBaseChange :=
  displaysBaseChange .directed

inductive Letter : Mode → Mode → Type where
  | C : Letter .flat .directed
  | H : Letter .directed .flat
  | Q : Letter .directed .flat
  | R : Letter .directed .directed

namespace Letter

/-- Output indices determine the input indices read by a left action.
Reversal conjugates only the horizontal simplex maps. -/
def indices : Letter m n → Index n ⥤ Index m
  | .C => CategoryTheory.Prod.snd _ _
  | .H => CategoryTheory.Prod.sectR (op ⦋0⦌) _
  | .Q => Functor.diag _
  | .R => SimplexCategory.rev.op.prod (𝟭 _)

/-- A letter acts on a context map by reading its component at the same index. -/
def act (L : Letter m n) : Context.{u} m ⥤ Context.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj L.indices

/-- A fresh child of a fresh child reads the parent by composing index maps
in the reverse order of the two semantic actions. -/
theorem act_pair (L : Letter m n) (K : Letter n p) :
    L.act.{u} ⋙ K.act = (Functor.whiskeringLeft _ _ _).obj (K.indices ⋙ L.indices) := rfl

theorem act_pair_map_comp (L : Letter m n) (K : Letter n p)
    {X Y Z : Context.{u} m} (f : X ⟶ Y) (g : Y ⟶ Z) :
    K.act.map (L.act.map (f ≫ g)) =
      K.act.map (L.act.map f) ≫ K.act.map (L.act.map g) := rfl

end Letter

/-- A table assigns a fiber to each base simplex and a restriction to each
arrow of the category of elements. The arrow records its source and target
base simplices. Functoriality is the pair of table restriction laws. -/
abbrev Table {J : Type} [Category.{0} J] (X : J ⥤ Type u) := X.Elements ⥤ Type u

namespace Table

variable {J K : Type} [Category.{0} J] [Category.{0} K]
variable {X Y Z : J ⥤ Type u}

/-- Substituting the base simplex leaves the entry in the chosen fiber. -/
def reindex (A : Table X) (f : Y ⟶ X) : Table Y :=
  f.mapElements ⋙ A

theorem reindex_id (A : Table X) : A.reindex (𝟙 X) = A := rfl

theorem reindex_comp (A : Table X) (g : Z ⟶ Y) (f : Y ⟶ X) :
    A.reindex (g ≫ f) = (A.reindex f).reindex g := rfl

def readElements (F : K ⥤ J) (X : J ⥤ Type u) :
    (F ⋙ X).Elements ⥤ X.Elements where
  obj x := X.elementsMk (F.obj x.obj) x.val
  map f := ⟨F.map f.hom, f.map_val⟩
  map_id _ := Functor.Elements.Hom.ext (F.map_id _)
  map_comp f g := Functor.Elements.Hom.ext (F.map_comp f.hom g.hom)

/-- Reindex the restriction arrows as well as the fiber indices. -/
def precompose (A : Table X) (F : K ⥤ J) : Table (F ⋙ X) :=
  readElements F X ⋙ A

theorem precompose_reindex (A : Table X) (F : K ⥤ J) (f : Y ⟶ X) :
    (A.reindex f).precompose F =
      (A.precompose F).reindex (Functor.whiskerLeft F f) := rfl

/-- Over equal target simplices, arrows with the same underlying restriction
give the same total entry. -/
private theorem entry_congr (A : Table X) {x : X.Elements} {i : J} {y z : X.obj i}
    (f : x ⟶ X.elementsMk i y) (g : x ⟶ X.elementsMk i z)
    (h : y = z) (e : f.hom = g.hom) (a : A.obj x) :
    (⟨y, A.map f a⟩ : (t : X.obj i) × A.obj (X.elementsMk i t)) =
      ⟨z, A.map g a⟩ := by
  subst z
  rw [Functor.Elements.Hom.ext e]

/-- The chosen comprehension uses pairs, with the new entry depending on the
actual base simplex in the first component. -/
def total (A : Table X) : J ⥤ Type u where
  obj i := (x : X.obj i) × A.obj (X.elementsMk i x)
  map f := ↾fun x => ⟨X.map f x.1, A.map (Functor.Elements.homMk f rfl) x.2⟩
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro x
    let p : X.elementsMk i x.1 ⟶ X.elementsMk i (X.map (𝟙 i) x.1) :=
      Functor.Elements.homMk (𝟙 i) rfl
    have h := ConcreteCategory.congr_hom (X.map_id i) x.1
    have e := A.entry_congr p (𝟙 _) h rfl x.2
    simpa [p] using e
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    let p : X.elementsMk _ x.1 ⟶ X.elementsMk _ (X.map f x.1) :=
      Functor.Elements.homMk f rfl
    let q : X.elementsMk _ (X.map f x.1) ⟶ X.elementsMk _ (X.map g (X.map f x.1)) :=
      Functor.Elements.homMk g rfl
    let r : X.elementsMk _ x.1 ⟶ X.elementsMk _ (X.map (f ≫ g) x.1) :=
      Functor.Elements.homMk (f ≫ g) rfl
    have h := ConcreteCategory.congr_hom (X.map_comp f g) x.1
    have e := A.entry_congr r (p ≫ q) h rfl x.2
    simpa [p, q, r] using e

def proj (A : Table X) : A.total ⟶ X where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

/-- The lift acts on the base simplex and retains the new entry. -/
def lift (A : Table X) (f : Y ⟶ X) : (A.reindex f).total ⟶ A.total where
  app i := ↾fun x => ⟨f.app i x.1, x.2⟩
  naturality i j d := by
    apply ConcreteCategory.hom_ext
    intro x
    let p : Y.elementsMk i x.1 ⟶ Y.elementsMk j (Y.map d x.1) :=
      Functor.Elements.homMk d rfl
    let q : X.elementsMk i (f.app i x.1) ⟶ X.elementsMk j (X.map d (f.app i x.1)) :=
      Functor.Elements.homMk d rfl
    exact A.entry_congr (f.mapElements.map p) q (f.naturality_apply d x.1) rfl x.2

@[simp]
theorem lift_proj (A : Table X) (f : Y ⟶ X) :
    A.lift f ≫ A.proj = (A.reindex f).proj ≫ f := rfl

/-- A square of chosen comprehensions is cartesian on each set of simplices. -/
theorem lift_isPullback (A : Table X) (f : Y ⟶ X) :
    IsPullback (A.lift f) (A.reindex f).proj A.proj f := by
  apply IsPullback.of_forall_isPullback_app
  intro i
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩ ⟨hab, hxy⟩
    change x = y at hxy
    subst y
    apply congrArg (Sigma.mk x)
    exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp hab).2
  · rintro ⟨x, a⟩ y h
    change x = f.app i y at h
    subst x
    exact ⟨⟨y, a⟩, rfl, rfl⟩

theorem precompose_total (A : Table X) (F : K ⥤ J) :
    (A.precompose F).total = F ⋙ A.total := rfl

theorem precompose_proj (A : Table X) (F : K ⥤ J) :
    (A.precompose F).proj = Functor.whiskerLeft F A.proj := rfl

theorem precompose_lift (A : Table X) (F : K ⥤ J) (f : Y ⟶ X) :
    (A.precompose F).lift (Functor.whiskerLeft F f) =
      Functor.whiskerLeft F (A.lift f) := rfl

end Table

section FreshBlock

variable {m n : Mode} (L : Letter m n) {X Y : Context.{u} m} (f : Y ⟶ X)
variable (A : Table (L.act.obj X)) (B : Table A.total)

/-- The child with two declarations: the second table is substituted over the
lift through the first declaration. The parent is acted on before either lift. -/
abbrev freshTotal :=
  (B.reindex (A.lift (L.act.map f))).total

/-- The map between the two-declaration children keeps both entries. -/
abbrev freshLift : freshTotal L f A B ⟶ B.total :=
  B.lift (A.lift (L.act.map f))

/-- The projection lives inside the child whose base is the acted parent. -/
abbrev freshProj : freshTotal L f A B ⟶ L.act.obj Y :=
  (B.reindex (A.lift (L.act.map f))).proj ≫ (A.reindex (L.act.map f)).proj

theorem freshBlock_isPullback :
    IsPullback (freshLift L f A B) (freshProj L f A B)
      (B.proj ≫ A.proj) (L.act.map f) :=
  (B.lift_isPullback (A.lift (L.act.map f))).paste_vert (A.lift_isPullback (L.act.map f))

/-- If the two declarations are displays over their actual child prefixes,
the retained-entry lift gives displays over the new prefixes. -/
theorem freshBlock_displays (hA : displays n A.proj) (hB : displays n B.proj) :
    displays n (A.reindex (L.act.map f)).proj ∧
      displays n (B.reindex (A.lift (L.act.map f))).proj :=
  ⟨MorphismProperty.of_isPullback (A.lift_isPullback (L.act.map f)) hA,
    MorphismProperty.of_isPullback (B.lift_isPullback (A.lift (L.act.map f))) hB⟩

/-- Successive changes of parent retain both entries in the same order. -/
theorem freshLift_comp {Z : Context.{u} m} (g : Z ⟶ Y) :
    freshLift L (g ≫ f) A B =
      freshLift L g (A.reindex (L.act.map f)) (B.reindex (A.lift (L.act.map f))) ≫
        freshLift L f A B := rfl

/-- The chosen nested pairs present the categorical pullback of the old
child projection. Its projections recover the retained-entry lift and
the base projection. -/
noncomputable def freshBlockComparison :
    freshTotal L f A B ≅ pullback (B.proj ≫ A.proj) (L.act.map f) :=
  (freshBlock_isPullback L f A B).isoPullback

@[reassoc (attr := simp)]
theorem freshBlockComparison_hom_fst :
    (freshBlockComparison L f A B).hom ≫ pullback.fst _ _ = freshLift L f A B :=
  (freshBlock_isPullback L f A B).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem freshBlockComparison_hom_snd :
    (freshBlockComparison L f A B).hom ≫ pullback.snd _ _ = freshProj L f A B :=
  (freshBlock_isPullback L f A B).isoPullback_hom_snd

/-- The comparison is natural for a further change of the parent.
The map between the chosen pullbacks is induced by the acted parent
map on the base and the identity on the original child. -/
theorem freshBlockComparison_naturality {Z : Context.{u} m} (g : Z ⟶ Y) :
    freshLift L g (A.reindex (L.act.map f)) (B.reindex (A.lift (L.act.map f))) ≫
        (freshBlockComparison L f A B).hom =
      (freshBlockComparison L (g ≫ f) A B).hom ≫
        pullback.map (B.proj ≫ A.proj) (L.act.map (g ≫ f))
          (B.proj ≫ A.proj) (L.act.map f) (𝟙 _) (L.act.map g) (𝟙 _)
          (by simp) (by simp) := by
  apply pullback.hom_ext
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    simp only [Category.assoc, freshBlockComparison_hom_fst, pullback.map, pullback.lift_fst,
      Category.comp_id]
    exact (freshBlockComparison_hom_fst L (g ≫ f) A B).symm
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    simp only [Category.assoc, freshBlockComparison_hom_snd, pullback.map, pullback.lift_snd]
    exact (freshBlockComparison_hom_snd_assoc L (g ≫ f) A B (L.act.map g)).symm

end FreshBlock

end RzkBridge.C1Actions
