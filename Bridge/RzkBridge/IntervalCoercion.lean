import RzkBridge.EvaluateRestriction

/-!
# Generic forgetting in the extended interval telescope

The final judgments of the Hub #1402 probe (comment 7688134094).
The variable lives over the projection from the restriction display.
-/

open CategoryTheory Limits Cardinal RzkCore Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.IntervalTelescope RzkBridge.IntervalObstruction

namespace RzkBridge.IntervalCoercion

-- The generic forgetful term and its judgment on the face.
def Γz := Γ.withTerm T
def Az : Expr := .var 3
def bz : Expr := .recOr left (.var 2) right (.var 1)
def Tz : Expr := .restrict Az face bz
def z : Expr := .var 0
def cz : Expr := .coerce (.lam Tz (.var 0)) Az z
theorem formz : Derivable L (.isType Γz Az .zero) := form.weakenTerm formed rfl
theorem bzd : Derivable L (.hasType (Γz.withFace face) bz Az) :=
  boundary.weakenTerm (formed.assumeFace (φ := face) rfl) rfl
theorem zd : Derivable L (.hasType Γz z Tz) :=
  .var (A := T) (i := 0) (.extendContext ctx formed rfl) rfl
theorem czd : Derivable L (.hasType Γz cz Az) :=
  .coerceApp (.restrictForget (.restrictForm formz bzd)) formz zd
theorem czbd : Derivable L (.convTerm (Γz.withFace face) cz bz Az) :=
  .restrictBoundary (formz.assumeFace (φ := face) rfl) (bzd.assumeFace (φ := face) rfl)
     (zd.assumeFace (φ := face) rfl) (.assume (List.mem_cons_self ..))

theorem weaken_b : b.renameTerm Nat.succ = bz := rfl
theorem weaken_T : T.renameTerm Nat.succ = Tz := rfl
theorem weaken_A : A.renameTerm Nat.succ = Az := rfl

/-- Partial inverse to weakening. The round trip excludes the new variable. -/
def lower (e : Expr) : Option Expr :=
  let old := e.renameTerm Nat.pred
  if old.renameTerm Nat.succ = e then some old else none

theorem lower_bz : lower bz = some b := by
  simp only [lower, show bz.renameTerm Nat.pred = b from rfl, weaken_b, ↓reduceIte]

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

abbrev table := EvaluateRestriction.table K (IntervalBoundary.recOr K)
abbrev extended := (table K).display.total
abbrev drop := (table K).display.proj

theorem evaluated :
    (EvaluateRestriction.evaluate K (𝟙 (context K)) T).map (K.decode 0) = some (table K) := by
  rw [EvaluateRestriction.evaluate_decode K _ _ (EvaluateRestriction.prescription_T K),
    RealizedTable.reindex_id]

def telescopeZ : InterpretedTelescope (ordinalSplit μ) (extended K) :=
  (telescope K).extend (table K)

theorem depthZ : (telescopeZ K).depth = Γz.types.length := rfl

theorem lookup_z : (telescopeZ K).lookup (ordinalComprehension μ) 0 =
    some ⟨(table K).reindex (drop K), (ordinalComprehension μ).generic (table K)⟩ := rfl

theorem lookup_old (i : Nat) :
    (telescopeZ K).lookup (ordinalComprehension μ) (i+1) =
      ((telescope K).lookup (ordinalComprehension μ) i).map fun ⟨B, v⟩ =>
        ⟨B.reindex (drop K), (ordinalComprehension μ).reindex (drop K) v⟩ := rfl

abbrev Element := EvaluateRestriction.Element K (IntervalBoundary.recOr K) (drop K)

/-- Read the only slot with the restriction type and use the decoding
comparison to return a term in the decoded type. -/
def newestElement (i : Nat) : Option (Element K) := by
  classical
  exact if i = 0 then
    ((telescopeZ K).lookup (ordinalComprehension μ) i).bind fun v =>
      if h : v.1 = (table K).reindex (drop K) then
        some (v.2.transport (h.trans (EvaluateRestriction.decode_test K _ _).symm))
      else none
    else none

theorem newest_zero :
    newestElement K 0 = some (EvaluateRestriction.generic K (IntervalBoundary.recOr K)) := by
  simp only [newestElement, lookup_z, Option.bind_some]
  rfl

/-- Only the checked inclusion from this particular restriction to A. -/
def coercion : Expr → Option (SmallReedyDisplay.Over (lookupTy K).display.proj (drop K))
  | .coerce (.lam input (.var 0)) output (.var i) =>
    if input = Tz ∧ output = Az then
      (newestElement K i).map (EvaluateRestriction.forgetTerm K _ _)
    else none
  | _ => none

theorem coercion_cz : coercion K cz =
    some (EvaluateRestriction.forgetTerm K (IntervalBoundary.recOr K) (drop K)
      (EvaluateRestriction.generic K _)) := by
  simp [cz, z, coercion, newest_zero]

/-- The result is a section of the weakened ambient type. -/
def weakenedSection : Section (ordinalSplit μ) ((lookupTy K).reindex (drop K)) :=
  (ordinalComprehension μ).unpair (drop K) (lookupTy K)
    (EvaluateRestriction.forgetTerm K (IntervalBoundary.recOr K) (drop K)
      (EvaluateRestriction.generic K _))

variable {D E : BisimplicialSet.{0}}

def test (e : Expr) (f : D ⟶ extended K) : Option (D ⟶ (lookupTy K).display.total) :=
  (coercion K e).map fun a => f ≫ a.val

theorem test_typed (f : D ⟶ extended K) :
    test K cz f = some (f ≫ ((ordinalComprehension μ).pair (drop K) (lookupTy K)
      (weakenedSection K)).val) := by
  rw [test, coercion_cz, Option.map_some]
  have eq := (ordinalComprehension μ).pair_unpair (drop K) (lookupTy K)
    (EvaluateRestriction.forgetTerm K (IntervalBoundary.recOr K) (drop K)
      (EvaluateRestriction.generic K _))
  exact congrArg (fun a => some (f ≫ a)) (congrArg Subtype.val eq.symm)

theorem test_cz (f : D ⟶ extended K) :
    test K cz f = some (f ≫ ((lookupTy K).restrictionForget (IntervalBoundary.recOr K)
      (EvaluateRestriction.reedy_at K _)).val) := by
  rw [test, coercion_cz, Option.map_some, EvaluateRestriction.generic_forget]

theorem natural (e : Expr) (f : D ⟶ extended K) (g : E ⟶ D) :
    test K e (g ≫ f) = (test K e f).map (g ≫ ·) := by
  unfold test
  cases coercion K e <;> simp

/-- Substitute a decoded term for z. Evaluating the generic coercion at
the resulting pair computes forgetting of that very term. -/
theorem substitute (σ : D ⟶ context K)
    (v : EvaluateRestriction.Element K (IntervalBoundary.recOr K) σ) :
    test K cz ((ordinalComprehension μ).pair σ (table K)
      (v.transport (EvaluateRestriction.decode_test K _ σ))).val =
    some (EvaluateRestriction.forgetTerm K _ σ v).val := by
  rw [test_cz]
  rfl

def weakTest (e : Expr) (p : D ⟶ IntervalBoundary.face K) :
    Option (D ⟶ (lookupTy K).display.total) :=
  (lower e).bind fun old => IntervalRecOr.test K old p

theorem weak_bz (p : D ⟶ IntervalBoundary.face K) :
    weakTest K bz p = IntervalRecOr.test K b p := by
  rw [weakTest, lower_bz, Option.bind_some]

theorem weak_natural (e : Expr) (p : D ⟶ IntervalBoundary.face K) (g : E ⟶ D) :
    weakTest K e (g ≫ p) = (weakTest K e p).map (g ≫ ·) := by
  unfold weakTest
  cases lower e with
  | none => rfl
  | some a => exact IntervalRecOr.natural K a p g

/-- The semantic equation for czbd on every test of the weakened face. -/
theorem boundary_test (f : D ⟶ extended K) (p : D ⟶ IntervalBoundary.face K)
    (w : f ≫ drop K = p ≫ IntervalBoundary.inc K) :
    test K cz f = weakTest K bz p := by
  rw [test, coercion_cz, Option.map_some, weak_bz]
  exact (EvaluateRestriction.original_boundary K (drop K) f _ p w).symm

end

end RzkBridge.IntervalCoercion
