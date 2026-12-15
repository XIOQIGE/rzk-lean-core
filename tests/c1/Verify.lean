import RzkCore.C1.Verify

namespace RzkCore.C1.Verify.Tests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev origin : Block 0 0 := .empty .top

private abbrev familyAt {k n : Nat} (r : IntervalExpr k) : TypeAt k n 0 :=
  .family (.line r)

private abbrev base : Block 0 1 := origin.snoc (familyAt .zero)

private abbrev i : IntervalExpr 1 := .coord 0
private abbrev zeroFace : Tope 1 := .le i .zero
private abbrev domain (guard : Tope 1) : Block 1 1 := base.domain 1 guard
private abbrev fiber : TypeAt 1 1 0 := familyAt i
private abbrev x : Term 1 1 := .var (0 : Fin 1)
private abbrev observer : Term 1 2 := .line i
private abbrev patches (first second : Tope 1) : PatchList 1 1 :=
  .cons first x (.cons second x .nil)

private abbrev label (guard first second : Tope 1) : Label 0 1 1 0 :=
  .mk 1 guard fiber (patches first second) (.moving observer)

private abbrev withSection (guard first second : Tope 1) : Block 0 2 :=
  base.snoc (.extension (label guard first second))

private abbrev sectionLabel (guard first second : Tope 1) : Label 0 2 1 0 :=
  .mk 1 guard (familyAt i)
    (.cons first (.var (0 : Fin 2)) (.cons second (.var (0 : Fin 2)) .nil))
    (.moving (.line i))

private abbrev sectionVar : Term 0 2 := .var (Fin.last 1)

private def lineProof (Γ : Block k n) (r : IntervalExpr k) :
    Forest [.typing Γ (.line r) .marked] :=
  .cons .line (leaf .marked) .nil

private def familyProof (Γ : Block k n) (r : IntervalExpr k) :
    Forest [.form Γ (familyAt r)] :=
  .cons .family (lineProof Γ r) .nil

private def validBase : Forest [.valid base] :=
  .cons .snoc (leaf .empty ::ᶠ familyProof origin .zero) .nil

private def validDomain (guard : Tope 1) : Forest [.valid (domain guard)] :=
  .cons .domain validBase .nil

-- Each conversion explicitly uses both inequalities on the actual restricted scope.
private def xAt (Γ : Block 1 1) (variableProof : Forest [.typing Γ x (familyAt .zero)]) :
    Forest [.typing Γ x fiber] := by
  let equality : Forest [.termEq Γ (.line .zero) (.line i) .marked] :=
    .cons .lineEq (lineProof Γ .zero ::ᶠ lineProof Γ i ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil
  let types : Forest [.typeEq Γ (familyAt .zero) fiber] :=
    .cons .familyEq (familyProof Γ .zero ::ᶠ familyProof Γ i ::ᶠ equality) .nil
  exact .cons .convert (variableProof ::ᶠ types ::ᶠ familyProof Γ i) .nil

private def patchTyping (guard face : Tope 1) :
    Forest [.typing ((domain guard).restrict face) x fiber] :=
  let Γ := (domain guard).restrict face
  let valid : Forest [.valid Γ] := .cons .restrict (validDomain guard) .nil
  let typed : Forest [.typing Γ x (Γ.lookup (0 : Fin 1)).type] :=
    .cons (.lookup 0) valid .nil
  xAt Γ typed

private def patchCoverage (guard first second : Tope 1) :
    Forest [.patchTypes (domain guard) fiber (patches first second)] :=
  .cons .typesCons
    (patchTyping guard first ::ᶠ
      .cons .typesCons (patchTyping guard second ::ᶠ leaf .typesNil) .nil) .nil

private def patchOverlap (guard first second : Tope 1) :
    Forest [.overlaps (domain guard) fiber (patches first second)] :=
  let Γ := ((domain guard).restrict first).restrict second
  let valid : Forest [.valid Γ] :=
    .cons .restrict (.cons .restrict (validDomain guard) .nil) .nil
  let typed : Forest [.typing Γ x (Γ.lookup (0 : Fin 1)).type] :=
    .cons (.lookup 0) valid .nil
  let equality : Forest [.termEq Γ x x fiber] := .cons .reflTerm (xAt Γ typed) .nil
  .cons .overlapsCons
    (.cons .rowCons (equality ::ᶠ leaf .rowNil) .nil ::ᶠ
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil

private def movingFormation (guard first second : Tope 1) :
    Forest [.form base (.extension (label guard first second))] :=
  let body := familyProof (domain guard) i
  .cons .extension
    (body ::ᶠ patchCoverage guard first second ::ᶠ patchOverlap guard first second ::ᶠ
      .cons .moving (body ::ᶠ lineProof ((domain guard).snoc fiber) i) .nil) .nil

private def sectionValid (guard first second : Tope 1) :
    Forest [.valid (withSection guard first second)] :=
  .cons .snoc (validBase ::ᶠ movingFormation guard first second) .nil

private def sectionTyping (guard first second : Tope 1)
    (valid : Forest [.valid (withSection guard first second)]) :
    Forest [.typing (withSection guard first second) sectionVar
      (.extension (sectionLabel guard first second))] :=
  let Γ := withSection guard first second
  let typed : Forest [.typing Γ sectionVar (Γ.lookup (Fin.last 1)).type] :=
    .cons (.lookup (Fin.last 1)) valid .nil
  typed

private abbrev tupleAt (r : IntervalExpr 0) : ShapeTuple 0 1 := fun _ => r

private def forceFirst (guard first second : Tope 1) (r : IntervalExpr 0)
    (request : Nat) (result : LiteralTerm 0 2) (type : LiteralType 0 2) :
    Forest [.forced (withSection guard first second) (sectionLabel guard first second)
      sectionVar (tupleAt r) request result type] :=
  let valid := sectionValid guard first second
  .cons (.force 0)
    (valid ::ᶠ sectionTyping guard first second valid ::ᶠ leaf .entails ::ᶠ leaf .patchFirst ::ᶠ
      leaf .entails ::ᶠ leaf .index ::ᶠ leaf .termLiteral ::ᶠ leaf .typeLiteral) .nil

private def forceSecond (guard first second : Tope 1) (r : IntervalExpr 0) (request : Nat) :
    Forest [.forced (withSection guard first second) (sectionLabel guard first second)
      sectionVar (tupleAt r) request (.var 0) (.family (.line r))] :=
  let valid := sectionValid guard first second
  .cons (.force 1)
    (valid ::ᶠ sectionTyping guard first second valid ::ᶠ leaf .entails ::ᶠ
      .cons .patchNext (leaf .patchFirst) .nil ::ᶠ
      leaf .entails ::ᶠ leaf .index ::ᶠ leaf .termLiteral ::ᶠ leaf .typeLiteral) .nil

private def zeroFirst :=
  forceFirst .top zeroFace zeroFace .zero 0 (.var 0) (.family (.line .zero))

private def zeroSecond := forceSecond .top zeroFace zeroFace .zero 1

-- The formulas and values coincide, and their intersection is inhabited.
example : ((domain .top).restrict zeroFace |>.restrict zeroFace).guard.checkEntails .bot = false :=
  rfl

#guard (verify zeroFirst).isSome
#guard (verify zeroSecond).isSome

example : CheckedTermEq (withSection .top zeroFace zeroFace)
    (.eval (sectionLabel .top zeroFace zeroFace) sectionVar (tupleAt .zero))
    (.var (0 : Fin 2)) (familyAt .zero) :=
  (verify_sound (proof := zeroFirst) rfl).equation

example : ∃ face value,
    PatchAt ((.cons zeroFace (.var (0 : Fin 2))
      (.cons zeroFace (.var (0 : Fin 2)) .nil)) : PatchList 1 2) 1 face value :=
  let selected := (verify_sound (proof := zeroSecond) rfl).selection.2
  let ⟨face, value, patch, _⟩ := selected
  ⟨face, value, patch⟩

-- Even though both occurrences have the same formula and value, the
-- certificate for the second position cannot answer the first request.
example : ∃ d, Decorated.erase d = zeroFirst :=
  (verify_iff_decorated zeroFirst).mp rfl

example : ¬ ∃ d, Decorated.erase d = forceSecond .top zeroFace zeroFace .zero 0 := by
  intro h
  have bad := (verify_iff_decorated _).mpr h
  exact Bool.noConfusion (show false = true from bad)

-- Only the requested index changes. Both positions really are forced at zero.
#guard (verify (forceSecond .top zeroFace zeroFace .zero 0)).isNone

-- The second patch now asks to convert x : P(0) to P(i) on the unrestricted domain.
-- The selected first patch, its result and every other written guard test stay valid.
#guard (verify
  (forceFirst .top zeroFace .top .zero 0 (.var 0) (.family (.line .zero)))).isNone

-- The domain and face are independent checks. The patch is valid everywhere in
-- the zero-only domain, and the true face is entailed even at the excluded tuple.
#guard (verify
  (forceFirst zeroFace .top .top .zero 0 (.var 0) (.family (.line .zero)))).isSome
#guard (verify
  (forceFirst zeroFace .top .top .one 0 (.var 0) (.family (.line .one)))).isNone

-- Here the domain is true and only the selected face fails at one.
#guard (verify
  (forceFirst .top zeroFace zeroFace .one 0 (.var 0) (.family (.line .one)))).isNone

#guard (verify
  (forceFirst .top zeroFace zeroFace .zero 0 (.var 1) (.family (.line .zero)))).isNone
#guard (verify
  (forceFirst .top zeroFace zeroFace .zero 0 (.var 0) (.family (.line .one)))).isNone

-- This separate proof supplies the local mathematical evidence directly.
private def decoratedLeaf (rule : Rule [] goal) (side : rule.condition) : Decorated [goal] :=
  .cons rule side .nil .nil

private def decoratedPrepend : Decorated [goal] → Decorated rest → Decorated (goal :: rest)
  | .cons rule side children .nil, rest => .cons rule side children rest

local infixr:65 " ::ᵈ " => decoratedPrepend

private abbrev constantLabel (n : Nat) : Label 0 n 0 0 :=
  .mk 0 .top .marked (.cons .top (.line .zero) .nil) (.moving (.line .zero))

private abbrev constantContext : Block 0 1 := origin.snoc (.extension (constantLabel 0))
private abbrev emptyTuple : ShapeTuple 0 0 := Fin.elim0

private theorem topImpliesTop : Tope.Entails (.top : Tope 0) .top :=
  fun _ _ _ => rfl

private def decoratedForce :
    Decorated [.forced constantContext (constantLabel 1) (.var (Fin.last 0))
      emptyTuple 0 (.line .zero) .marked] :=
  let Γ := origin.domain 0 .top
  let body : Decorated [.form Γ .marked] := decoratedLeaf .marked True.intro
  let patch : Decorated [.typing (Γ.restrict .top) (.line .zero) .marked] :=
    .cons .line True.intro (decoratedLeaf .marked True.intro) .nil
  let observer : Decorated [.typing (Γ.snoc (.marked : TypeAt 0 0 0)) (.line .zero) .marked] :=
    .cons .line True.intro (decoratedLeaf .marked True.intro) .nil
  let types : Decorated [.patchTypes Γ .marked (.cons .top (.line .zero) .nil)] :=
    .cons .typesCons True.intro (patch ::ᵈ decoratedLeaf .typesNil True.intro) .nil
  let overlaps : Decorated [.overlaps Γ .marked (.cons .top (.line .zero) .nil)] :=
    .cons .overlapsCons True.intro
      (decoratedLeaf .rowNil True.intro ::ᵈ decoratedLeaf .overlapsNil True.intro) .nil
  let form : Decorated [.form origin (.extension (constantLabel 0))] :=
    .cons .extension True.intro
      (body ::ᵈ types ::ᵈ overlaps ::ᵈ .cons .moving True.intro (body ::ᵈ observer) .nil) .nil
  let valid : Decorated [.valid constantContext] :=
    .cons .snoc True.intro (decoratedLeaf .empty True.intro ::ᵈ form) .nil
  let sectionType : Decorated
      [.typing constantContext (.var (Fin.last 0)) (.extension (constantLabel 1))] :=
    .cons (.lookup (Fin.last 0)) True.intro valid .nil
  .cons (.force 0) (by trivial)
    (valid ::ᵈ sectionType ::ᵈ decoratedLeaf .entails topImpliesTop ::ᵈ
      decoratedLeaf .patchFirst True.intro ::ᵈ decoratedLeaf .entails topImpliesTop ::ᵈ
      decoratedLeaf .index rfl ::ᵈ decoratedLeaf .termLiteral rfl ::ᵈ decoratedLeaf .typeLiteral rfl)
    .nil

example : (verify decoratedForce.erase).isSome = true :=
  verify_complete decoratedForce

#guard (verify decoratedForce.erase).isSome

end RzkCore.C1.Verify.Tests
