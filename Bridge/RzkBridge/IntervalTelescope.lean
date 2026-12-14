import RzkBridge.DecodedInterval

/-!
# The universe and two ordinary variables over the horizontal interval

Over the edge we first extend by a level-zero code. Extend by its decoding,
then by the weakening of the same decoding. Substituting the selected code
and two sections computes the generic code and both generic elements.
-/

open Semantics CategoryTheory Cardinal
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.SelectedBool RzkBridge.DecodedInterval

namespace RzkBridge.IntervalTelescope

noncomputable section

variable {μ : Cardinal.{0}} {X Y Z : BisimplicialSet.{0}}

private theorem reindex_transport {M : SplitComprehensionCat} (P : Comprehension M)
    {Γ Δ : M.Ctx} (f : M.Subst Γ Δ) {A B : M.Ty Δ} (e : A = B) (s : Section M A) :
    P.reindex f (s.transport e) =
      (P.reindex f s).transport (congrArg (M.reindexTy f) e) := by
  cases e
  rfl

private theorem generic_pair (f : X ⟶ Y) (A : RealizedTable μ μ Y)
    {B : RealizedTable μ μ X} (e : A.reindex f = B) (s : Section (ordinalSplit μ) B)
    (h : (A.reindex A.display.proj).reindex
      ((ordinalComprehension μ).pair f A (s.transport e.symm)).val = B) :
    ((ordinalComprehension μ).reindex
      ((ordinalComprehension μ).pair f A (s.transport e.symm)).val
      ((ordinalComprehension μ).generic A)).transport h = s := by
  have g := congrArg (Section.transport (M := ordinalSplit μ) e)
    ((ordinalComprehension μ).reindex_generic_pair f A (s.transport e.symm))
  rw [Section.transport_trans, Section.transport_trans] at g
  exact g

private theorem weaken (p : Y ⟶ Z) (q : X ⟶ Y) (r : X ⟶ Z) (w : q ≫ p = r)
    {A : RealizedTable μ μ Z} {B : RealizedTable μ μ X}
    (e : (A.reindex p).reindex q = B) (d : A.reindex r = B) (s : Section (ordinalSplit μ) A) :
    ((ordinalComprehension μ).reindex q ((ordinalComprehension μ).reindex p s)).transport e =
      ((ordinalComprehension μ).reindex r s).transport d := by
  subst r
  rw [← (ordinalComprehension μ).reindex_comp, Section.transport_trans]

variable (L : OrdinalHierarchy μ 3) (u v : Bool)

abbrev universeTy := (L.family 0).U H
abbrev overCode := (universeTy L).display.total
abbrev dropCode := (universeTy L).display.proj

def genericCode : L.Code (overCode L) 0 :=
  ((ordinalComprehension μ).generic (universeTy L)).transport ((L.family 0).stable (dropCode L))

abbrev firstTy := L.decode 0 (genericCode L)
abbrev overFirst := (firstTy L).display.total
abbrev dropFirst := (firstTy L).display.proj
abbrev secondTy := (firstTy L).reindex (dropFirst L)
abbrev context := (secondTy L).display.total
abbrev dropSecond := (secondTy L).display.proj
abbrev toCode : context L ⟶ overCode L := dropSecond L ≫ dropFirst L
abbrev interval : context L ⟶ H := toCode L ≫ dropCode L

def withCode : H ⟶ overCode L :=
  ((ordinalComprehension μ).pair (𝟙 H) (universeTy L)
    ((code L 0 H).transport ((L.family 0).stable (𝟙 H)).symm)).val

theorem code_proj : withCode L ≫ dropCode L = 𝟙 H :=
  ((ordinalComprehension μ).pair (𝟙 H) (universeTy L)
    ((code L 0 H).transport ((L.family 0).stable (𝟙 H)).symm)).property

theorem code_beta : L.subst (withCode L) (genericCode L) = code L 0 H := by
  unfold OrdinalHierarchy.subst genericCode
  rw [reindex_transport, Section.transport_trans]
  exact generic_pair (𝟙 H) (universeTy L) ((L.family 0).stable (𝟙 H)) (code L 0 H) _

theorem first_eq : (firstTy L).reindex (withCode L) = ambient L :=
  (L.decode_subst (withCode L) (genericCode L)).symm.trans (congrArg (L.decode 0) (code_beta L))

def withFirst : H ⟶ overFirst L :=
  ((ordinalComprehension μ).pair (withCode L) (firstTy L)
    ((value L 0 H u).transport (first_eq L).symm)).val

theorem first_proj : withFirst L u ≫ dropFirst L = withCode L :=
  ((ordinalComprehension μ).pair (withCode L) (firstTy L)
    ((value L 0 H u).transport (first_eq L).symm)).property

theorem second_eq : (secondTy L).reindex (withFirst L u) = ambient L := by
  rw [secondTy, ← RealizedTable.reindex_comp, first_proj, first_eq]

def assign : H ⟶ context L :=
  ((ordinalComprehension μ).pair (withFirst L u) (secondTy L)
    ((value L 0 H v).transport (second_eq L u).symm)).val

theorem second_proj : assign L u v ≫ dropSecond L = withFirst L u :=
  ((ordinalComprehension μ).pair (withFirst L u) (secondTy L)
    ((value L 0 H v).transport (second_eq L u).symm)).property

theorem toCode_assign : assign L u v ≫ toCode L = withCode L := by
  rw [toCode, ← Category.assoc, second_proj, first_proj]

theorem interval_assign : assign L u v ≫ interval L = 𝟙 H := by
  rw [interval, ← Category.assoc, toCode_assign, code_proj]

/-- The lookup of A traverses both term extensions. -/
def lookupCode : L.Code (context L) 0 := L.subst (toCode L) (genericCode L)

theorem lookupCode_assign : L.subst (assign L u v) (lookupCode L) = code L 0 H := by
  apply ((L.family 0).sections H).injective
  rw [lookupCode, L.read_subst, L.read_subst, ← Category.assoc, toCode_assign,
    ← L.read_subst, code_beta]

abbrev lookupTy := (secondTy L).reindex (dropSecond L)

theorem decode_lookup : L.decode 0 (lookupCode L) = lookupTy L :=
  L.decode_subst (toCode L) (genericCode L)

theorem lookupTy_assign : (lookupTy L).reindex (assign L u v) = ambient L := by
  rw [← decode_lookup, ← L.decode_subst, lookupCode_assign]

/-- x is weakened over y. Both lookups are sections of the same table. -/
def older : Section (ordinalSplit μ) (lookupTy L) :=
  (ordinalComprehension μ).reindex (dropSecond L) ((ordinalComprehension μ).generic (firstTy L))

def newest : Section (ordinalSplit μ) (lookupTy L) :=
  (ordinalComprehension μ).generic (secondTy L)

theorem older_assign :
    ((ordinalComprehension μ).reindex (assign L u v) (older L)).transport
      (lookupTy_assign L u v) = value L 0 H u := by
  refine (weaken (dropSecond L) (assign L u v) (withFirst L u) (second_proj L u v)
    (lookupTy_assign L u v) (second_eq L u) ((ordinalComprehension μ).generic (firstTy L))).trans ?_
  exact generic_pair (withCode L) (firstTy L) (first_eq L) (value L 0 H u) (second_eq L u)

theorem newest_assign :
    ((ordinalComprehension μ).reindex (assign L u v) (newest L)).transport
      (lookupTy_assign L u v) = value L 0 H v :=
  generic_pair (withFirst L u) (secondTy L) (second_eq L u) (value L 0 H v) (lookupTy_assign L u v)

variable (f : X ⟶ H)

theorem lookupCode_test :
    L.subst (f ≫ assign L u v) (lookupCode L) = code L 0 X := by
  apply ((L.family 0).sections X).injective
  rw [L.read_subst, Category.assoc, ← L.read_subst, lookupCode_assign, ← L.read_subst,
    subst_code]

theorem lookupTy_test :
    (lookupTy L).reindex (f ≫ assign L u v) = decoded L 0 X := by
  rw [← decode_lookup, ← L.decode_subst, lookupCode_test]

/-- Evaluation after changing test recovers the reindexed section. -/
theorem term_test (s : Section (ordinalSplit μ) (lookupTy L))
    (b : Section (ordinalSplit μ) (ambient L))
    (e : ((ordinalComprehension μ).reindex (assign L u v) s).transport
      (lookupTy_assign L u v) = b) :
    ((ordinalComprehension μ).reindex (f ≫ assign L u v) s).transport (lookupTy_test L u v f) =
      ((ordinalComprehension μ).reindex f b).transport
        ((L.decode_subst f (code L 0 H)).symm.trans (congrArg (L.decode 0) (subst_code L 0 f))) := by
  subst b
  rw [reindex_transport, ← (ordinalComprehension μ).reindex_comp,
    Section.transport_trans, Section.transport_trans]

private theorem read_transport {A B : RealizedTable μ μ X} (e : A = B)
    (s : Section (ordinalSplit μ) A) (k : B.display.total ⟶ Bit) :
    (s.transport e).val ≫ k =
      s.val ≫ changeSource (M := ordinalSplit μ) e.symm k := by
  cases e
  rfl

private theorem read_value (b : Bool) (Y : BisimplicialSet.{0}) :
    (family L 0).sections Y ((value L 0 Y b).transport (comparison L 0 Y)) = color Y b :=
  (read_transport (comparison L 0 Y) (value L 0 Y b) ((family L 0).map Y)).trans
    (value_read L 0 Y b)

theorem value_test (b : Bool) :
    ((ordinalComprehension μ).reindex f (value L 0 H b)).transport
      ((L.decode_subst f (code L 0 H)).symm.trans (congrArg (L.decode 0) (subst_code L 0 f))) =
    value L 0 X b := by
  have h := (family L 0).sections_reindex f ((value L 0 H b).transport (comparison L 0 H))
  rw [read_value, color_comp, ← read_value L b X, reindex_transport,
    Section.transport_trans] at h
  have e := congrArg (Section.transport (M := ordinalSplit μ) (comparison L 0 X).symm)
    (((family L 0).sections X).injective h)
  rw [Section.transport_trans, Section.transport_trans] at e
  exact e

theorem older_test :
    ((ordinalComprehension μ).reindex (f ≫ assign L u v) (older L)).transport
      (lookupTy_test L u v f) = value L 0 X u :=
  (term_test L u v f _ _ (older_assign L u v)).trans (value_test L f u)

theorem newest_test :
    ((ordinalComprehension μ).reindex (f ≫ assign L u v) (newest L)).transport
      (lookupTy_test L u v f) = value L 0 X v :=
  (term_test L u v f _ _ (newest_assign L u v)).trans (value_test L f v)

end

end RzkBridge.IntervalTelescope
