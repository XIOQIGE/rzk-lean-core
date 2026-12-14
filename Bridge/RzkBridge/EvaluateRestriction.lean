import RzkBridge.IntervalRecOr

/-!
# The raw interval restriction at a test

Evaluate its ambient variable and the two-branch boundary. The resulting
name is natural in the test. An element of its decoding over a test
forgets to a value that agrees on every further test reaching the face.
-/

open CategoryTheory Limits Cardinal RzkCore Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.IntervalTelescope RzkBridge.IntervalBoundary

namespace RzkBridge.EvaluateRestriction

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

abbrev Prescription := IntervalRecOr.Result K

/-- Read the sole universe slot in this telescope. -/
def universeEntry (i : Nat) : Option (K.Code (context K) 0) := by
  classical
  exact if i = 2 then
    ((IntervalObstruction.telescope K).lookup (ordinalComprehension μ) i).bind fun z =>
      if h : z.1 = (K.family 0).U (context K) then some (z.2.transport h) else none
    else none

theorem universeEntry_two : universeEntry K 2 = some (lookupCode K) := by
  simp only [universeEntry, IntervalObstruction.lookup_A, Option.bind_some]
  rfl

/-- Keep the checked identification with the common ambient table.
Unsupported guards or branches return no result. -/
def prescription : Expr → Option (Prescription K) := by
  classical
  exact fun e => match e with
    | .restrict (.var i) φ b =>
      if φ = IntervalObstruction.face then
        (universeEntry K i).bind fun a =>
          if K.decode 0 a = lookupTy K then IntervalRecOr.evaluate K b else none
      else none
    | _ => none

theorem prescription_restrict (b : Expr) :
    prescription K (.restrict IntervalObstruction.A IntervalObstruction.face b) =
      IntervalRecOr.evaluate K b := by
  simp [prescription, IntervalObstruction.A, universeEntry_two, decode_lookup]

theorem prescription_T : prescription K IntervalObstruction.T = some (recOr K) := by
  rw [IntervalObstruction.T, prescription_restrict, IntervalRecOr.original]

variable (a : Prescription K)

theorem reedy_at : IsReedyFibration a.proj :=
  a.horizontal_reedy (i := inclusion) (faceSquare K) (lookupTy K).display.reedy

def code : K.Code (context K) 0 :=
  K.restrictionName 0 (lookupTy K) a (reedy_at K a) (IntervalRestriction.lookup_small K)

abbrev table := (lookupTy K).restriction a (reedy_at K a)

theorem decode_code : K.decode 0 (code K a) = table K a :=
  K.decode_restrictionName 0 _ _ _ (IntervalRestriction.lookup_small K)

variable {X Y : BisimplicialSet.{0}} (σ : X ⟶ context K)

def evaluate (e : Expr) : Option (K.Code X 0) :=
  (prescription K e).map fun b => K.subst σ (code K b)

theorem evaluate_of {e : Expr} (h : prescription K e = some a) :
    evaluate K σ e = some (K.subst σ (code K a)) := by
  rw [evaluate, h, Option.map_some]

theorem evaluate_T :
    evaluate K σ IntervalObstruction.T = some (K.subst σ (IntervalRestriction.name K)) :=
  evaluate_of K (recOr K) σ (prescription_T K)

theorem evaluate_assign (u v : Bool) :
    evaluate K (assign K u v) IntervalObstruction.T = some (DecodedInterval.restrictedCode K u v) := by
  rw [evaluate_T, IntervalRestriction.name_assign]

theorem natural (f : Y ⟶ X) (e : Expr) :
    evaluate K (f ≫ σ) e = (evaluate K σ e).map (K.subst f) := by
  unfold evaluate
  cases prescription K e with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.some.injEq]
    apply ((K.family 0).sections Y).injective
    rw [K.read_subst, K.read_subst, K.read_subst, Category.assoc]

theorem decode_test : K.decode 0 (K.subst σ (code K a)) = (table K a).reindex σ := by
  rw [K.decode_subst, decode_code]

theorem evaluate_decode {e : Expr} (h : prescription K e = some a) :
    (evaluate K σ e).map (K.decode 0) = some ((table K a).reindex σ) := by
  rw [evaluate_of K a σ h, Option.map_some, decode_test]

/-- A section of the decoded result on the test. -/
abbrev Element := Section (ordinalSplit μ) (K.decode 0 (K.subst σ (code K a)))

def forgetTerm (z : Element K a σ) :
    SmallReedyDisplay.Over (lookupTy K).display.proj σ :=
  let t := (ordinalComprehension μ).pair σ (table K a) (z.transport (decode_test K a σ))
  let d := (lookupTy K).restrictionForget a (reedy_at K a)
  ⟨t.val ≫ d.val, by rw [Category.assoc, d.property]; exact t.property⟩

variable (f : Y ⟶ X)

theorem decode_comp : (K.decode 0 (K.subst σ (code K a))).reindex f =
    K.decode 0 (K.subst (f ≫ σ) (code K a)) := by
  rw [decode_test, decode_test, RealizedTable.reindex_comp]

def pullTerm (z : Element K a σ) : Element K a (f ≫ σ) :=
  ((ordinalComprehension μ).reindex f z).transport (decode_comp K a σ f)

private theorem transport_reindex {N : SplitComprehensionCat} (P : Comprehension N)
    {B D : N.Ctx} (g : N.Subst B D) {U V : N.Ty D} (e : U = V) (s : Section N U) :
    P.reindex g (s.transport e) =
      (P.reindex g s).transport (congrArg (N.reindexTy g) e) := by
  cases e
  rfl

theorem forget_natural (z : Element K a σ) :
    forgetTerm K a (f ≫ σ) (pullTerm K a σ f z) =
      SmallReedyDisplay.precompose (forgetTerm K a σ z) f := by
  have h := (ordinalComprehension μ).pair_precomp σ f (table K a)
    (z.transport (decode_test K a σ))
  rw [transport_reindex, Section.transport_trans] at h
  apply Subtype.ext
  dsimp only [forgetTerm, pullTerm, SmallReedyDisplay.precompose]
  rw [Section.transport_trans, ← Category.assoc]
  exact congrArg (fun k => k ≫ ((lookupTy K).restrictionForget a (reedy_at K a)).val) h.symm

/-- Agreement on every further test landing in the face. -/
theorem forget_boundary (z : Element K a σ) (p : Y ⟶ face K) (w : f ≫ σ = p ≫ inc K) :
    f ≫ (forgetTerm K a σ z).val = p ≫ a.val := by
  let r := (ordinalComprehension μ).pair σ (table K a) (z.transport (decode_test K a σ))
  let d := (lookupTy K).restrictionComparison a (reedy_at K a)
  let : IsIso d := (lookupTy K).restrictionComparison_isIso a (reedy_at K a)
  have hd : d ≫ (table K a).display.proj = a.proj :=
    ((lookupTy K).restriction_pullback a (reedy_at K a)).w.trans (Category.comp_id _)
  have hr : r.val ≫ (table K a).display.proj = σ := r.property
  have eq : (f ≫ r.val ≫ inv d) ≫ a.proj = p ≫ inc K := by
    rw [← hd, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hr, w]
  change f ≫ r.val ≫ inv d ≫ a.forget = p ≫ a.val
  rw [← Category.assoc r.val, ← Category.assoc f, a.compute _ _ eq,
    Category.assoc, a.boundary_forget]

theorem original_boundary (z : Element K (recOr K) σ)
    (p : Y ⟶ face K) (w : f ≫ σ = p ≫ inc K) :
    IntervalRecOr.test K IntervalObstruction.b p =
      some (f ≫ (forgetTerm K (recOr K) σ z).val) := by
  rw [IntervalRecOr.test, IntervalRecOr.original, Option.map_some, forget_boundary K _ σ f z p w]

/-- There is a genuine generic element over the projection, even for
the restriction with no section over the whole telescope. -/
def generic : Element K a (table K a).display.proj :=
  ((ordinalComprehension μ).generic (table K a)).transport
    (decode_test K a (table K a).display.proj).symm

theorem generic_forget :
    (forgetTerm K a (table K a).display.proj (generic K a)).val =
      ((lookupTy K).restrictionForget a (reedy_at K a)).val := by
  dsimp only [forgetTerm, generic]
  rw [Section.transport_trans]
  change ((ordinalComprehension μ).pair (table K a).display.proj (table K a)
    ((ordinalComprehension μ).generic (table K a))).val ≫ _ = _
  rw [(ordinalComprehension μ).pair_generic]
  exact Category.id_comp _

theorem element_iff (u v : Bool) :
    Nonempty (Element K (recOr K) (assign K u v)) ↔ u = v := by
  unfold Element
  rw [K.decode_subst]
  exact IntervalRestriction.assigned_iff K u v

end

end RzkBridge.EvaluateRestriction
