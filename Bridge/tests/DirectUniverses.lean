import RzkBridge.DirectUniverses
import RzkBridge.IntervalObstruction

open CategoryTheory RzkCore Semantics RzkBridge
open RzkBridge.IntervalTelescope RzkBridge.IntervalObstruction RzkBridge.Direct
open LeanFormalizations.CompleteSegalSpaces

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)
private abbrev base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
local notation "Interp" => initial L K base
private abbrev two : Level := .succ (.succ .zero)

private theorem checked : CheckedTelescope L Γ.types :=
  .cons (.cons (.cons .nil ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩))
    ((PrincipalLevel.var (i := 0) rfl).universeType zero))
    ((PrincipalLevel.var (i := 1) rfl).universeType zero)

private theorem raised : Initial L Γ (.hasType Γ A (.univ two)) :=
  .liftMember (l := .succ .zero) (.liftMember (.var (A := U) (k := 2) rfl) (l := .zero) (j := .succ .zero)
    ⟨trivial, by decide⟩ (by decide)) ⟨trivial, by decide⟩ (by decide)

private theorem testSound {q : Judgment} (d : Initial L Γ q) :
    Derivable L q ∧ (Interp).Valid q :=
  Initial.sound (L := L) (μ := μ) (ctx := Γ) (q := q) K base d rfl checked

example : Derivable L (.hasType Γ A (.univ two)) ∧ (Interp).Valid (.hasType Γ A (.univ two)) :=
  testSound K raised

example : (Interp).Valid (.isType Γ A two) :=
  (testSound K (Initial.typeOfMember raised ⟨trivial, by decide⟩)).2

example : (Interp).Valid (.hasType Γ x A) :=
  (testSound K (Initial.var (A := .var 0) (k := 1) rfl)).2

example : (Interp).Valid (.hasType Γ U (.univ two)) := by
  have d : Initial L Γ (.hasType Γ U (.univ two)) :=
    .memberOfType (.liftType (l := .succ .zero) (.form ((PrincipalLevel.univ .zero).universeType
      ⟨trivial, by decide⟩)) ⟨trivial, by decide⟩ (by decide))
  exact (testSound K d).2

private theorem extend {γ : TyCtx} {A : Expr} {G : Tel μ} {T : RealizedTable μ μ G.1}
    (c : evalTel L K HorizontalEnds.H γ = some G) (t : evalType L K γ G A = some T) :
    evalTel L K HorizontalEnds.H ((.id, A) :: γ) = some (G.extend T) := by
  simp only [evalTel, c, Option.bind_some, t, Option.map_some]

-- Reconstruct the existing three-variable telescope from its raw declarations.
private theorem actual : evalTel L K HorizontalEnds.H Γ.types = some ⟨context K, telescope K⟩ := by
  let G : Tel μ := ⟨HorizontalEnds.H, .base (M := ordinalSplit μ) HorizontalEnds.H⟩
  let V := G.extend (universeTy K)
  let a : Slot L K V 0 .zero :=
    ⟨zero, genericCode K, by
      have pack {B : BisimplicialSet.{0}} {X Y : RealizedTable μ μ B}
          (e : X = Y) (t : Section (ordinalSplit μ) X) :
          (⟨X, t⟩ : InterpretedTerm (ordinalSplit μ) B) = ⟨Y, t.transport e⟩ := by cases e; rfl
      exact congrArg some (pack ((K.family 0).stable (dropCode K))
        ((ordinalComprehension μ).generic (universeTy K)))⟩
  have u : evalType L K [] G U = some (universeTy K) :=
    eval_univ (L := L) (H := K) (G := G) (Γ := []) zero
  have e : evalType L K [(.id, U)] V (.var 0) = some (firstTy K) :=
    a.eval (Γ := [(.id, U)]) rfl
  have w : evalType L K ((.id, .var 0) :: [(.id, U)]) (V.extend (firstTy K))
      (.var 1) = some (secondTy K) :=
    a.eval_weaken (A := .var 0) (Γ := [(.id, U)]) (firstTy K) rfl
  have h : evalTel L K HorizontalEnds.H [] = some G := rfl
  have u' := extend K h u
  have e' := extend K u' e
  have c := extend K (γ := [(.id, .var 0), (.id, U)])
    (G := V.extend (firstTy K)) (T := secondTy K) (A := .var 1) e' w
  rw [show Γ.types = [(.id, .var 1), (.id, .var 0), (.id, U)] from rfl]
  exact c.trans (congrArg some (show (V.extend (firstTy K)).extend (secondTy K) =
    (⟨context K, telescope K⟩ : Tel μ) from rfl))

-- Lifting the oldest variable twice does not change the table seen
-- even after substituting a concrete pair of opposite colors.
example (u v : Bool) :
    K.decode 2 (K.subst (assign K u v) (K.lift (i := 0) (j := 2) (by decide)
      (lookupCode K))) = DecodedInterval.ambient K := by
  rw [K.subst_lift, K.decode_lift, lookupCode_assign]

example : K.cumulativeValues.read (telescope K) 2 =
    some (K.cumulativeValues.encode (K.lift (i := 0) (j := 2) (by decide) (lookupCode K))) := by
  rw [SectionValues.read, lookup_A, Option.map_some, K.encode_lift]

example : evalType L K Γ.types ⟨context K, telescope K⟩ A = some (lookupTy K) := by
  let v : Slot L K ⟨context K, telescope K⟩ 2 .zero := ⟨zero, lookupCode K, lookup_A K⟩
  exact (v.eval (Γ := Γ.types) rfl).trans (congrArg some (decode_lookup K))

example : K.cumulativeValues.read (telescope K) 1 ≠ K.cumulativeValues.read (telescope K) 0 := by
  intro eq
  rw [SectionValues.read, SectionValues.read, lookup_x, lookup_y,
    Option.map_some, Option.map_some] at eq
  have h : older K = newest K := K.cumulativeValues.faithful (Option.some.inj eq)
  have e := older_assign K false true
  rw [h, newest_assign] at e
  have w := congrArg (fun t : Section (ordinalSplit μ) (DecodedInterval.ambient K) =>
    t.val ≫ SelectedBool.read K 0 HorizontalEnds.H) e
  change (SelectedBool.value K 0 HorizontalEnds.H true).val ≫ _ =
    (SelectedBool.value K 0 HorizontalEnds.H false).val ≫ _ at w
  rw [SelectedBool.value_read, SelectedBool.value_read] at w
  have d := congrArg (fun f : HorizontalEnds.H ⟶ HorizontalEnds.Bit =>
    ((HorizontalEnds.left ≫ HorizontalEnds.ends ≫ f).app zeroDegree).app zeroDegree PUnit.unit) w
  exact Bool.false_ne_true d.symm

example : evalType L K Γ.types ⟨context K, telescope K⟩ (.univ (.succ two)) = none := by
  have h : ¬ L.Allows (.succ two) := fun e => (Nat.lt_irrefl 3) e.2
  simp only [evalType, dite_eq_right h]

example : evalType L K Γ.types ⟨context K, telescope K⟩ x = none := by
  simp only [evalType, x, Γ, Context.withTerm, List.getElem?_cons_succ, List.getElem?_cons_zero]

-- An inhabited stack with exactly the replay height, using the standard size bounds.
example : (initial L (OrdinalHierarchy.standard.{0} 3) base).Valid (.hasType Γ A (.univ two)) :=
  (testSound (OrdinalHierarchy.standard.{0} 3) raised).2

end
