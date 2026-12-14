import RzkBridge.HomReindex
import RzkBridge.IntervalCoercionFace
import RzkBridge.LocalInterpretation

/-!
# Compatible-section interpretation of the extended interval coercion

The same raw evaluator applies in the full telescope and on its
endpoint face. A generalized change of base retains all four slots.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.IntervalCoercion RzkBridge.IntervalObstruction
open RzkBridge.IntervalTelescope

namespace RzkBridge.Direct.Interval

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

structure Frame where
  G : Tel μ
  f : G.1 ⟶ extended K
  slots : ∀ i, G.2.lookup (ordinalComprehension μ) i =
    ((telescopeZ K).lookup (ordinalComprehension μ) i).map
      ((SectionValues.tagged (ordinalComprehension μ)).pull f)
  boundary : Option {p : G.1 ⟶ IntervalBoundary.face K //
    p ≫ IntervalBoundary.inc K = f ≫ drop K}

def full : Frame K where
  G := ⟨extended K, telescopeZ K⟩
  f := 𝟙 _
  slots i := by
    let V := SectionValues.tagged (ordinalComprehension μ)
    exact (show (telescopeZ K).lookup (ordinalComprehension μ) i =
      ((telescopeZ K).lookup (ordinalComprehension μ) i).map (V.pull (𝟙 _)) by
        rw [show V.pull (𝟙 (extended K)) = id from funext V.pull_id, Option.map_id]
        rfl)
  boundary := none

def ends : Frame K where
  G := ⟨IntervalCoercionFace.context K, IntervalCoercionFace.telescope K⟩
  f := IntervalCoercionFace.forget K
  slots := IntervalCoercionFace.lookup K
  boundary := some ⟨_, IntervalCoercionFace.toBoundary_inc K⟩

namespace Frame

variable {K} (F : Frame K)

abbrev σ := F.f ≫ drop K
abbrev ambient := (lookupTy K).reindex F.σ
abbrev restricted := (table K).reindex F.σ
abbrev variableZ := (ordinalComprehension μ).reindex F.f
    ((ordinalComprehension μ).generic (table K))

theorem lookup : F.G.2.lookup (ordinalComprehension μ) 0 =
    some ⟨F.restricted, F.variableZ⟩ := by
  rw [F.slots, lookup_z]
  rfl

def slotA : Slot L K F.G 3 .zero where
  allowed := zero
  code := K.subst F.σ (lookupCode K)
  lookup := by
    rw [F.slots, lookup_old, lookup_A]
    let V := SectionValues.tagged (ordinalComprehension μ)
    have h := V.pull_comp (drop K) F.f ⟨_, lookupCode K⟩
    have pack {B : BisimplicialSet.{0}} {X Y : RealizedTable μ μ B}
        (e : X = Y) (t : Section (ordinalSplit μ) X) :
        (⟨X, t⟩ : InterpretedTerm (ordinalSplit μ) B) = ⟨Y, t.transport e⟩ := by cases e; rfl
    exact congrArg some (h.symm.trans (pack ((K.family 0).stable F.σ)
      ((ordinalComprehension μ).reindex F.σ (lookupCode K))))

def source (e : Expr) : Option (EvaluateRestriction.Prescription K) :=
  (lower e).bind (EvaluateRestriction.prescription K)

theorem source_Tz : source (K := K) Tz = some (IntervalBoundary.recOr K) := by
  have ht : lower Tz = some T := by
    simp only [lower, show Tz.renameTerm Nat.pred = T from rfl, weaken_T, ite_true]
  rw [source, ht, Option.bind_some, EvaluateRestriction.prescription_T]

/-- Start with the actual code slots. A restriction is evaluated by
lowering to the original prescription and substituting into its name. -/
def type (e : Expr) : Option (RealizedTable μ μ F.G.1) :=
  match e with
  | .restrict .. =>
    (source (K := K) e).map fun a => K.decode 0 (K.subst F.σ (EvaluateRestriction.code K a))
  | _ => evalType L K Γz.types F.G e

theorem ambient_type : F.type Az = some F.ambient := by
  have e := F.slotA.eval (Γ := Γz.types) rfl
  have w : K.decode 0 (K.subst F.σ (lookupCode K)) = F.ambient := by
    rw [K.decode_subst, decode_lookup]
  exact e.trans (congrArg some w)

theorem restricted_type : F.type Tz = some F.restricted := by
  change (source (K := K) Tz).map _ = _
  rw [source_Tz, Option.map_some]
  exact congrArg some (EvaluateRestriction.decode_test K _ F.σ)

/-- Pull back the forgetful map associated to the supplied prescription. -/
def hom (X Y : RealizedTable μ μ F.G.1) : Expr → Option (RealizedTable.Hom X Y)
  | .lam input (.var 0) =>
    (source (K := K) input).bind fun a =>
      checkHom X Y (((lookupTy K).restrictionForget a (EvaluateRestriction.reedy_at K a)).reindex F.σ)
  | _ => none

abbrev forget : RealizedTable.Hom F.restricted F.ambient :=
  (weakenedForget K).reindex F.f

theorem hom_forget : F.hom F.restricted F.ambient (.lam Tz (.var 0)) = some F.forget := by
  rw [hom, source_Tz, Option.bind_some]
  let d := (lookupTy K).restrictionForget (IntervalBoundary.recOr K)
    (EvaluateRestriction.reedy_at K _)
  exact (checkHom_ok (d.reindex F.σ)).trans (congrArg some (d.reindex_comp (drop K) F.f))

/-- Coercion application uses the actual variable, type and morphism evaluators. -/
def apply (Y : RealizedTable μ μ F.G.1) (input output : Expr) (i : ℕ) :
    Option (Section (ordinalSplit μ) Y) :=
  if output = Az then
    (F.G.2.lookup (ordinalComprehension μ) i).bind fun x =>
      (F.hom x.1 Y input).map fun m => (ordinalComprehension μ).mapSection m x.2
  else none

def glue (Y : RealizedTable μ μ F.G.1) (e : Expr) :
    Option (Section (ordinalSplit μ) Y) :=
  F.boundary.bind fun p =>
    ((lower e).bind (IntervalRecOr.evaluate K)).bind fun a =>
      check Y ⟨F.ambient, (ordinalComprehension μ).unpair F.σ (lookupTy K)
        ⟨p.val ≫ a.val, by
          change (p.val ≫ a.val) ≫ (lookupTy K).display.proj = _
          rw [Category.assoc, TypedBoundary.over]
          exact p.property⟩⟩

def term (Y : RealizedTable μ μ F.G.1) : Expr → Option (Section (ordinalSplit μ) Y)
  | .coerce c B (.var i) => F.apply Y c B i
  | e@(.recOr ..) => F.glue Y e
  | _ => none

def ops : LocalOps F.G := ⟨F.type, F.term, F.hom⟩

theorem term_cz : F.term F.ambient cz =
    some ((ordinalComprehension μ).mapSection F.forget F.variableZ) := by
  unfold cz z
  rw [term, apply, ite_eq_left rfl, F.lookup, Option.bind_some]
  rw [F.hom_forget, Option.map_some]

theorem term_cz_pull : F.term F.ambient cz =
    some ((ordinalComprehension μ).reindex F.f (weakenedSection K)) :=
  F.term_cz.trans (congrArg some (mapSection_weakenedForget_test K F.f))

variable {P : Program μ} {ctx : Context}

theorem ops_ty (e : Expr) : F.ops.ty e = F.type e := rfl
theorem ops_term (T : RealizedTable μ μ F.G.1) (e : Expr) :
    F.ops.term T e = F.term T e := rfl
theorem ops_hom (X Y : RealizedTable μ μ F.G.1) (e : Expr) :
    F.ops.hom X Y e = F.hom X Y e := rfl

theorem subtype (h : Selected L P ctx F.ops) :
    (interpret L K P).Valid (.subType ctx Tz Az (.lam Tz (.var 0))) :=
  h.subtype (L := L) (H := K) (G := F.G) (A := Tz) (B := Az) (m := .lam Tz (.var 0))
    F.forget ((F.ops_ty Tz).trans F.restricted_type) ((F.ops_ty Az).trans F.ambient_type)
    ((F.ops_hom _ _ _).trans F.hom_forget)

theorem variable_valid (h : Selected L P ctx F.ops) :
    (interpret L K P).Valid (.hasType ctx z Tz) :=
  h.var (L := L) (H := K) (G := F.G) (A := Tz) (i := 0) F.variableZ
    ((F.ops_ty Tz).trans F.restricted_type) F.lookup

theorem typed (h : Selected L P ctx F.ops) :
    (interpret L K P).Valid (.hasType ctx cz Az) :=
  h.typed (L := L) (H := K) (G := F.G) (A := Az) (t := cz)
    ((ordinalComprehension μ).mapSection F.forget F.variableZ)
    ((F.ops_ty Az).trans F.ambient_type) trivial ((F.ops_term _ _).trans F.term_cz)

theorem ambient_formation (h : Selected L P ctx F.ops) :
    (interpret L K P).Valid (.isType ctx Az .zero) :=
  h.formed (L := L) (H := K) (G := F.G) (A := Az) (X := F.ambient) zero
    ((F.ops_ty Az).trans F.ambient_type)
    (RealizedTable.Small.reindex (T := lookupTy K) (IntervalRestriction.lookup_small K) F.σ)

theorem restricted_formation (h : Selected L P ctx F.ops) :
    (interpret L K P).Valid (.isType ctx Tz .zero) := by
  have small : (table K).Small (K.size 0) :=
    (lookupTy K).restriction_small (IntervalBoundary.recOr K)
      (EvaluateRestriction.reedy_at K _) (IntervalRestriction.lookup_small K)
  exact h.formed (L := L) (H := K) (G := F.G) (A := Tz) (X := F.restricted) zero
    ((F.ops_ty Tz).trans F.restricted_type) (small.reindex F.σ)

end Frame

abbrev onFace := Γz.withFace face

def program : Program μ := fun ctx =>
  if ctx = Γz then some ⟨_, (full K).ops⟩
  else if ctx = onFace then some ⟨_, (ends K).ops⟩
  else none

theorem select_full : Selected L (program K) Γz (full K).ops :=
  ⟨by simp only [program, ite_true], czd.checkedContext, depthZ K⟩

theorem select_face : Selected L (program K) onFace (ends K).ops := by
  refine ⟨?_, IntervalCoercionFace.checked, IntervalCoercionFace.depth K⟩
  have n : onFace ≠ Γz := by decide
  simp only [program, ite_eq_right n, ite_true]

theorem glue_bz : (ends K).term (ends K).ambient bz = some (IntervalCoercionFace.glued K) := by
  unfold bz
  rw [Frame.term, Frame.glue]
  rw [show lower (.recOr left (.var 2) right (.var 1)) = some b from lower_bz,
    Option.bind_some, IntervalRecOr.original]
  exact check_ok (IntervalCoercionFace.glued K)

theorem boundary : (interpret L K (program K)).Valid (.convTerm onFace cz bz Az) :=
  (select_face K).conversion (L := L) (G := (ends K).G) (H := K) (A := Az) (t := cz) (u := bz)
    (X := (ends K).ambient) (IntervalCoercionFace.coerced K) (IntervalCoercionFace.glued K)
    (((ends K).ops_ty Az).trans (ends K).ambient_type) trivial trivial
    (((ends K).ops_term _ _).trans (ends K).term_cz_pull)
    (((ends K).ops_term _ _).trans (glue_bz K))
    (IntervalCoercionFace.coercion_boundary K)

theorem prescribed : (interpret L K (program K)).Valid (.hasType onFace bz Az) :=
  (select_face K).typed (L := L) (G := (ends K).G) (H := K) (A := Az) (t := bz)
    (X := (ends K).ambient) (IntervalCoercionFace.glued K)
    (((ends K).ops_ty Az).trans (ends K).ambient_type) trivial
    (((ends K).ops_term _ _).trans (glue_bz K))

/-- The boundary term is available only under the endpoint assumption.
Merely changing the expected type cannot make it an ambient section. -/
theorem no_ambient_recOr : ¬ (interpret L K (program K)).Valid (.hasType Γz bz Az) := by
  have none : (full K).term (full K).ambient bz = Option.none := by
    unfold bz
    rw [Frame.term, Frame.glue]
    rfl
  exact (select_full K).reject (L := L) (G := (full K).G) (H := K) (A := Az) (t := bz)
    (X := (full K).ambient) (((full K).ops_ty Az).trans (full K).ambient_type)
    trivial (((full K).ops_term _ _).trans none)

/-- The raw coercion and boundary judgments hold in the same interpretation. -/
theorem pair_valid :
    (Derivable L (.hasType Γz cz Az) ∧ (interpret L K (program K)).Valid (.hasType Γz cz Az)) ∧
    (Derivable L (.convTerm onFace cz bz Az) ∧
      (interpret L K (program K)).Valid (.convTerm onFace cz bz Az)) :=
  ⟨⟨czd, (full K).typed (select_full K)⟩, czbd, boundary K⟩

end
end RzkBridge.Direct.Interval
