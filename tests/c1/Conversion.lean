import RzkCore.C1.Conversion

namespace RzkCore.C1.Conversion.Tests

open Judgment Verify

private def leaf (rule : Rule [] goal) (side : rule.condition := by trivial) :
    Decorated [goal] := .cons rule side .nil .nil

private def prepend : Decorated [goal] → Decorated rest → Decorated (goal :: rest)
  | .cons rule side children .nil, rest => .cons rule side children rest

local infixr:65 " ::ᵈ " => prepend

private abbrev origin (k : Nat) : Block k 0 := .empty .top
private abbrev familyAt {k n : Nat} (r : IntervalExpr k) : TypeAt k n 0 :=
  .family (.line r)
private abbrev i (k : Nat) : IntervalExpr (k + 1) := .coord (Fin.last k)
private abbrev base (k : Nat) : Block k 1 := (origin k).snoc (familyAt .zero)
private abbrev domain (k : Nat) : Block (k + 1) 1 := (base k).domain 1 .top
private abbrev firstFace (k : Nat) : Tope (k + 1) := .le (i k) .zero
private abbrev secondFace (r : IntervalExpr k) : Tope (k + 1) :=
  .le (.join (i k) (r.subst (ShapeTuple.weaken k 1))) .zero
private abbrev patches {n : Nat} (r : IntervalExpr k) : PatchList (k + 1) (n + 1) :=
  .cons (firstFace k) (.var (0 : Fin (n + 1)))
    (.cons (secondFace r) (.var (0 : Fin (n + 1))) .nil)

private abbrev fixtureLabel (r : IntervalExpr k) : Label k (n + 1) 1 0 :=
  .mk 1 .top (familyAt (i k)) (patches r) (.moving (.line (i k)))

private abbrev context (r : IntervalExpr k) : Block k 2 :=
  (base k).snoc (.extension (fixtureLabel r))

private def fixture (r : IntervalExpr k) : Application (context r) 1 :=
  ⟨.top, familyAt (i k), patches r, .moving (.line (i k)), Fin.last 1, fun _ => r⟩

private def line (Γ : Block k n) (r : IntervalExpr k) :
    Decorated [.typing Γ (.line r) .marked] :=
  .cons .line True.intro (leaf .marked) .nil

private def family (Γ : Block k n) (r : IntervalExpr k) :
    Decorated [.form Γ (familyAt r)] :=
  .cons .family True.intro (line Γ r) .nil

private def validBase (k : Nat) : Decorated [.valid (base k)] :=
  .cons .snoc True.intro (leaf .empty ::ᵈ family (origin k) .zero) .nil

private def validDomain (k : Nat) : Decorated [.valid (domain k)] :=
  .cons .domain True.intro (validBase k) .nil

private theorem zeroLe (φ : Tope k) (r : IntervalExpr k) :
    φ.Entails (.le .zero r) := by
  intro _ chain _
  rw [Tope.eval_le_eq_true_iff]
  intro v
  change false ≤ r.eval (chain.vertex v)
  cases r.eval (chain.vertex v) <;> decide

private theorem firstForcesZero : ((domain k).restrict (firstFace k)).guard.Entails
    (.le (i k) .zero) := by
  intro _ chain h
  change ((domain k).guard.eval chain && (firstFace k).eval chain) = true at h
  exact (Bool.and_eq_true_iff.mp h).2

private theorem secondForcesZero (r : IntervalExpr k) :
    ((domain k).restrict (secondFace r)).guard.Entails (.le (i k) .zero) := by
  intro _ chain h
  change ((domain k).guard.eval chain && (secondFace r).eval chain) = true at h
  have le := (Tope.eval_le_eq_true_iff _ _ _).mp (Bool.and_eq_true_iff.mp h).2
  rw [Tope.eval_le_eq_true_iff]
  intro v
  have atPoint := le v
  change ((i k).eval (chain.vertex v) ||
    (r.subst (ShapeTuple.weaken k 1)).eval (chain.vertex v)) ≤ false at atPoint
  change (i k).eval (chain.vertex v) ≤ false
  cases hi : (i k).eval (chain.vertex v)
  · decide
  · simpa [hi] using atPoint

private abbrev x (k : Nat) : Term (k + 1) 1 := .var (0 : Fin 1)

private def convertX (Γ : Block (k + 1) 1)
    (variableType : Decorated [.typing Γ (x k) (familyAt .zero)])
    (atZero : Γ.guard.Entails (.le (i k) .zero)) :
    Decorated [.typing Γ (x k) (familyAt (i k))] :=
  let termEq : Decorated [.termEq Γ (.line .zero) (.line (i k)) .marked] :=
    .cons .lineEq True.intro
      (line Γ .zero ::ᵈ line Γ (i k) ::ᵈ
        leaf .entails (zeroLe Γ.guard (i k)) ::ᵈ leaf .entails atZero) .nil
  let typeEq : Decorated [.typeEq Γ (familyAt .zero) (familyAt (i k))] :=
    .cons .familyEq True.intro (family Γ .zero ::ᵈ family Γ (i k) ::ᵈ termEq) .nil
  .cons (Rule.convert (Γ := Γ) (A := familyAt .zero) (t := x k)) True.intro
    (variableType ::ᵈ typeEq ::ᵈ family Γ (i k)) .nil

private def patchTypes (r : IntervalExpr k) :
    Decorated [.patchTypes (domain k) (familyAt (i k)) (patches r)] :=
  let firstBlock := (domain k).restrict (firstFace k)
  let secondBlock := (domain k).restrict (secondFace r)
  let firstValid : Decorated [.valid firstBlock] := .cons .restrict True.intro (validDomain k) .nil
  let secondValid : Decorated [.valid secondBlock] := .cons .restrict True.intro (validDomain k) .nil
  let first := convertX firstBlock (.cons (.lookup 0) True.intro firstValid .nil) firstForcesZero
  let second := convertX secondBlock (.cons (.lookup 0) True.intro secondValid .nil)
    (secondForcesZero r)
  .cons .typesCons True.intro
    (first ::ᵈ .cons .typesCons True.intro (second ::ᵈ leaf .typesNil) .nil) .nil

private abbrev overlapBlock (r : IntervalExpr k) : Block (k + 1) 1 :=
  ((domain k).restrict (firstFace k)).restrict (secondFace r)

private def patchOverlap (r : IntervalExpr k) :
    Decorated [.overlaps (domain k) (familyAt (i k)) (patches r)] :=
  let firstValid : Decorated [.valid ((domain k).restrict (firstFace k))] :=
    .cons .restrict True.intro (validDomain k) .nil
  let valid : Decorated [.valid (overlapBlock r)] := .cons .restrict True.intro firstValid .nil
  let typing := convertX (overlapBlock r) (.cons (.lookup 0) True.intro valid .nil) (by
    intro len chain h
    change (((domain k).restrict (firstFace k)).guard.eval chain && (secondFace r).eval chain) = true at h
    exact firstForcesZero len chain (Bool.and_eq_true_iff.mp h).1)
  let agreement : Decorated [.termEq (overlapBlock r) (x k)
      (x k) (familyAt (i k))] := .cons .reflTerm True.intro typing .nil
  .cons .overlapsCons True.intro
    (.cons .rowCons True.intro (agreement ::ᵈ leaf .rowNil) .nil ::ᵈ
      .cons .overlapsCons True.intro (leaf .rowNil ::ᵈ leaf .overlapsNil) .nil) .nil

private def premises (r : IntervalExpr k) : Premises (fixture r) :=
  let fiber := family (domain k) (i k)
  let observer := line ((domain k).snoc (familyAt (i k))) (i k)
  let formation : Decorated [.form (base k) (.extension (fixtureLabel r))] :=
    .cons .extension True.intro (fiber ::ᵈ patchTypes r ::ᵈ patchOverlap r ::ᵈ
      .cons .moving True.intro (fiber ::ᵈ observer) .nil) .nil
  let valid : Decorated [.valid (context r)] :=
    .cons .snoc True.intro (validBase k ::ᵈ formation) .nil
  let typed : Decorated [.typing (context r) (.var (Fin.last 1))
      ((context r).lookup (Fin.last 1)).type] :=
    .cons (.lookup (Fin.last 1)) True.intro valid .nil
  ⟨valid, typed⟩

private abbrev r : IntervalExpr 1 := .coord 0
private abbrev insertZero : ShapeTuple 0 1 := fun _ => .zero
private abbrev insertOne : ShapeTuple 0 1 := fun _ => .one

private def source := evaluate 2 (premises r)

private def isNeutral : Except (Failure app) (Evaluation app) → Bool
  | .ok ⟨_, _, .neutral _, _, _⟩ => true
  | _ => false

#guard isNeutral source

-- The zero insertion changes the shape dimension and forces both positions.
-- Each is also forced at the same inhabited point in the domain overlap.
#guard !(overlapBlock (.zero : IntervalExpr 0)).guard.checkEntails .bot

private def atZero : Premises ((fixture r).onShapes insertZero .top) :=
  premises (.zero : IntervalExpr 0)

private def atOne : Premises ((fixture r).onShapes insertOne .top) :=
  premises (.one : IntervalExpr 0)

private def zeroReading : Option (Evaluation ((fixture r).onShapes insertZero .top)) :=
  match source with
  | .error _ => none
  | .ok neutral =>
    (neutral.reevaluate insertZero .top (by intro _ _ _; rfl) 2 atZero).toOption.map Subtype.val

private def oneReading : Option (Evaluation ((fixture r).onShapes insertOne .top)) :=
  match source with
  | .error _ => none
  | .ok neutral =>
    (neutral.reevaluate insertOne .top (by intro _ _ _; rfl) 2 atOne).toOption.map Subtype.val

#guard match zeroReading with
  | some ⟨_, found, .forced index (.var j) (.family (.line .zero)) proof, _, _⟩ =>
    index == 0 && j.val == 0 && found.hits.map Hit.index == [0, 1] &&
      (verify proof.certificate).isSome
  | _ => false

#guard match oneReading with
  | some ⟨_, found, .neutral _, _, _⟩ => found.hits.isEmpty
  | _ => false

-- Extract the checked equation from the concrete successful reevaluation.
private def sourceChecked : Evaluation (fixture r) := source.toOption.get (by rfl)

private def changedAtZero :=
  sourceChecked.reevaluate insertZero .top (by intro _ _ _; rfl) 2 atZero

private def checkedAtZero := changedAtZero.toOption.get (by rfl)

example :
    CheckedTermEq (context (.zero : IntervalExpr 0))
      ((fixture r).term.subst (shapeMap insertZero 2)) (.var (0 : Fin 2)) (familyAt .zero) :=
  checkedAtZero.property

example (checked : Evaluation (fixture (.zero : IntervalExpr 0)))
    (first second : Hit (fixture (.zero : IntervalExpr 0)) (patches (.zero : IntervalExpr 0))) :
    CheckedTermEq (context (.zero : IntervalExpr 0))
      (instanceTerm first.value (fun _ => .zero)) (instanceTerm second.value (fun _ => .zero))
      (familyAt .zero) :=
  checked.reconcile first second

private def comparison := compare 2 atZero (.var 0) (.family (.line .zero))

#guard match comparison with
  | .ok ⟨index, proof⟩ => index == 0 && (verify proof.certificate).isSome
  | .error _ => false

example {proof : (index : Nat) × Replay ((fixture r).onShapes insertZero .top) index
    (.var 0) (.family (.line .zero))} (accepted : comparison = .ok proof) :
    CheckedTermEq (context (.zero : IntervalExpr 0)) (fixture (.zero : IntervalExpr 0)).term
      (.var (0 : Fin 2)) (familyAt .zero) :=
  compare_sound accepted

-- The head and tuple are identical. A different dependent result parameter
-- or a different term variable cannot replay as an exact equation.
#guard match compare 2 atZero (.var 0) (.family (.line .one)) with
  | .error .noCertificate => true
  | _ => false
#guard match compare 2 atZero (.var 1) (.family (.line .zero)) with
  | .error .noCertificate => true
  | _ => false

#guard match evaluate 1 atZero with
  | .error .exhausted => true
  | _ => false
#guard match compare 1 atZero (.var 0) (.family (.line .zero)) with
  | .error .exhausted => true
  | _ => false
#guard match compare 2 atZero (.var 0) (.family (.line .zero)) with
  | .ok _ => true
  | _ => false

-- Two distinct literal prescriptions agree on a live overlap by line
-- equality. Ask for the second one, so replay must retain its exact index.
private abbrev linePatches (n : Nat) : PatchList 1 n :=
  .cons (firstFace 0) (.line .zero) (.cons (firstFace 0) (.line (i 0)) .nil)

private abbrev lineContext (guard : Tope 1) : Block 0 1 :=
  (origin 0).snoc (.extension (.mk 1 guard .marked (linePatches 0) .plain))

private abbrev lineApp (guard : Tope 1) (r : IntervalExpr 0) :
    Application (lineContext guard) 1 :=
  ⟨guard, .marked, linePatches 1, .plain, 0, fun _ => r⟩

private def linePremises (guard : Tope 1) (r : IntervalExpr 0) : Premises (lineApp guard r) := by
  let base := (origin 0).domain 1 guard
  let face := base.restrict (firstFace 0)
  let overlap := face.restrict (firstFace 0)
  let types : Decorated [.patchTypes base .marked (linePatches 0)] :=
    .cons .typesCons True.intro (line face .zero ::ᵈ
      .cons .typesCons True.intro (line face (i 0) ::ᵈ leaf .typesNil) .nil) .nil
  let zeroRight : overlap.guard.Entails (.le (i 0) .zero) := by
    intro _ chain h
    change (face.guard.eval chain && (firstFace 0).eval chain) = true at h
    exact (Bool.and_eq_true_iff.mp h).2
  let equality : Decorated [.termEq overlap (.line .zero) (.line (i 0)) .marked] :=
    .cons .lineEq True.intro
      (line overlap .zero ::ᵈ line overlap (i 0) ::ᵈ
        leaf .entails (zeroLe overlap.guard (i 0)) ::ᵈ leaf .entails zeroRight) .nil
  let overlaps : Decorated [.overlaps base .marked (linePatches 0)] :=
    .cons .overlapsCons True.intro
      (.cons .rowCons True.intro (equality ::ᵈ leaf .rowNil) .nil ::ᵈ
        .cons .overlapsCons True.intro (leaf .rowNil ::ᵈ leaf .overlapsNil) .nil) .nil
  let formation : Decorated [.form (origin 0)
      (.extension (.mk 1 guard .marked (linePatches 0) .plain))] :=
    .cons .extension True.intro (leaf .marked ::ᵈ types ::ᵈ overlaps ::ᵈ leaf .plain) .nil
  let valid : Decorated [.valid (lineContext guard)] :=
    .cons .snoc True.intro (leaf .empty ::ᵈ formation) .nil
  let typed : Decorated [.typing (lineContext guard) (.var (0 : Fin 1))
      ((lineContext guard).lookup 0).type] := .cons (.lookup 0) True.intro valid .nil
  exact ⟨valid, typed⟩

private abbrev zeroJoin : IntervalExpr 0 := .join .zero .zero

#guard match compare 2 (linePremises .top zeroJoin) (.line zeroJoin) .marked with
  | .ok ⟨index, replayed⟩ => index == 1 && (verify replayed.certificate).isSome
  | _ => false

private def lineChecked :=
  (evaluate 2 (linePremises .top zeroJoin)).toOption.get (by rfl)

private def firstLine := lineChecked.found.hits[0]'(by decide)
private def secondLine := lineChecked.found.hits[1]'(by decide)

example : CheckedTermEq (lineContext .top) (.line .zero) (.line zeroJoin)
    (.marked : TypeAt 0 1 0) :=
  lineChecked.reconcile firstLine secondLine

#guard match evaluate 2 (linePremises (firstFace 0) .one) with
  | .error (.inadmissible _) => true
  | _ => false

end RzkCore.C1.Conversion.Tests
