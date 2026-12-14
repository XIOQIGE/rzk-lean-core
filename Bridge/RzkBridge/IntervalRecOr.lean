import RzkBridge.IntervalObstruction

/-!
# Evaluating endpoint recursors with variable branches

The evaluator reads the two variable indices from the raw syntax. The
semantic telescope supplies the sections. Descent on the endpoint cover
evaluates a test even when the test does not factor through one piece.
-/

open CategoryTheory Limits Cardinal RzkCore Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.IntervalTelescope RzkBridge.IntervalBoundary

namespace RzkBridge.IntervalRecOr

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

abbrev Term := Section (ordinalSplit μ) (lookupTy K)
abbrev Result := TypedBoundary (inc K) (lookupTy K).display.proj

/-- Only the two element slots of this telescope are supported. -/
def element (n : Nat) : Option (Term K) := by
  classical
  exact if n < 2 then
    ((IntervalObstruction.telescope K).lookup (ordinalComprehension μ) n).bind fun z =>
      if h : z.1 = lookupTy K then some (z.2.transport h) else none
    else none

theorem element_zero : element K 0 = some (newest K) := by
  simp only [element, IntervalObstruction.lookup_y, ite_eq_left (by decide : 0 < 2),
    Option.bind_some]
  rfl

theorem element_one : element K 1 = some (older K) := by
  simp only [element, IntervalObstruction.lookup_x, ite_eq_left (by decide : 1 < 2),
    Option.bind_some]
  rfl

theorem element_out {n : Nat} (h : 2 ≤ n) : element K n = none := by
  rw [element, ite_eq_right (not_lt.mpr h)]

variable (s t : Term K)

private theorem agree :
    fst K ≫ (branch K left s).val = snd K ≫ (branch K right t).val := by
  ext m n x
  exact ((empty K m n).false x).elim

def combine : Result K :=
  TypedBoundary.glue (intersectionSquare K) (covered K) _ _ (agree K s t)

theorem first_piece :
    intoFace K left ≫ (combine K s t).val = (intoFace K left ≫ inc K) ≫ s.val :=
  TypedBoundary.glue_left (intersectionSquare K) (covered K) _ _ (agree K s t)

theorem second_piece :
    intoFace K right ≫ (combine K s t).val = (intoFace K right ≫ inc K) ≫ t.val :=
  TypedBoundary.glue_right (intersectionSquare K) (covered K) _ _ (agree K s t)

/-- Evaluation is partial and restricted to the ordered guards of the probe. -/
def evaluate : Expr → Option (Result K)
  | .recOr l (.var i) r (.var j) =>
    if l = IntervalObstruction.left ∧ r = IntervalObstruction.right then
      (element K i).bind fun a => (element K j).map (combine K a)
    else none
  | _ => none

def branches (i j : Nat) : Expr :=
  .recOr IntervalObstruction.left (.var i) IntervalObstruction.right (.var j)

theorem evaluate_of_lookup {i j : Nat}
    (hi : element K i = some s) (hj : element K j = some t) :
    evaluate K (branches i j) = some (combine K s t) := by
  simp [branches, evaluate, hi, hj]

theorem original : evaluate K IntervalObstruction.b = some (recOr K) :=
  evaluate_of_lookup K _ _ (element_one K) (element_zero K)

theorem swapped : evaluate K (branches 0 1) = some (combine K (newest K) (older K)) :=
  evaluate_of_lookup K _ _ (element_zero K) (element_one K)

variable {X Y : BisimplicialSet.{0}}

def test (e : Expr) (f : X ⟶ face K) : Option (X ⟶ (lookupTy K).display.total) :=
  (evaluate K e).map fun a => f ≫ a.val

theorem natural (e : Expr) (f : X ⟶ face K) (g : Y ⟶ X) :
    test K e (g ≫ f) = (test K e f).map (g ≫ ·) := by
  unfold test
  cases evaluate K e <;> simp

private theorem on_piece (z : Term K) (k : Pt ⟶ Bit)
    (e : intoFace K k ≫ (combine K s t).val = (intoFace K k ≫ inc K) ≫
      z.val)
    (f : X ⟶ face K) (p : X ⟶ Pt) (w : p ≫ k = f ≫ vertex K) :
    f ≫ (combine K s t).val = (f ≫ inc K) ≫ z.val := by
  have a := sideSquare K k
  rw [← a.lift_snd p f w, Category.assoc, e, Category.assoc, Category.assoc, Category.assoc]

theorem test_left {i j : Nat} (hi : element K i = some s) (hj : element K j = some t)
    (f : X ⟶ face K) (p : X ⟶ Pt) (w : p ≫ left = f ≫ vertex K) :
    test K (branches i j) f = some ((f ≫ inc K) ≫ s.val) := by
  rw [test, evaluate_of_lookup K s t hi hj, Option.map_some]
  exact congrArg some (on_piece K s t s left (first_piece K s t) f p w)

theorem test_right {i j : Nat} (hi : element K i = some s) (hj : element K j = some t)
    (f : X ⟶ face K) (p : X ⟶ Pt) (w : p ≫ right = f ≫ vertex K) :
    test K (branches i j) f = some ((f ≫ inc K) ≫ t.val) := by
  rw [test, evaluate_of_lookup K s t hi hj, Option.map_some]
  exact congrArg some (on_piece K s t t right (second_piece K s t) f p w)

variable (u v : Bool)

def assigned (e : Expr) : Option (TypedBoundary ends (DecodedInterval.ambient K).display.proj) :=
  (evaluate K e).map fun r => r.pull (face_assign K u v) (ambientSquare K u v)

theorem assigned_original :
    assigned K u v IntervalObstruction.b = some (DecodedInterval.boundary K u v) := by
  rw [assigned, original, Option.map_some, recOr_assign]

private theorem swap_map :
    (DecodedInterval.boundary K v u).val ≫ ambientMap K u v =
      onFace K u v ≫ (combine K (newest K) (older K)).val := by
  apply (cover.isPushout meet).hom_ext
  · have h := on_piece K (newest K) (older K) (newest K) left (first_piece K _ _)
      (left ≫ onFace K u v) (𝟙 Pt)
      (by rw [Category.assoc, onFace_vertex, Category.id_comp, Category.comp_id])
    rw [← Category.assoc, DecodedInterval.boundary_left, Category.assoc (left ≫ ends),
      newest_map, ← Category.assoc left (onFace K u v), h]
    simp only [Category.assoc, onFace_inc]
  · have h := on_piece K (newest K) (older K) (older K) right (second_piece K _ _)
      (right ≫ onFace K u v) (𝟙 Pt)
      (by rw [Category.assoc, onFace_vertex, Category.id_comp, Category.comp_id])
    rw [← Category.assoc, DecodedInterval.boundary_right, Category.assoc (right ≫ ends),
      older_map, ← Category.assoc right (onFace K u v), h]
    simp only [Category.assoc, onFace_inc]

private theorem same_boundary {A B C : BisimplicialSet.{0}} {f : A ⟶ C} {g : B ⟶ C}
    {a b : TypedBoundary f g} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

theorem assigned_swapped :
    assigned K u v (branches 0 1) = some (DecodedInterval.boundary K v u) := by
  rw [assigned, swapped, Option.map_some]
  apply congrArg some
  apply same_boundary
  apply (ambientSquare K u v).hom_ext
  · rw [TypedBoundary.pull_val, swap_map]
  · rw [TypedBoundary.over, TypedBoundary.over]

end

end RzkBridge.IntervalRecOr
