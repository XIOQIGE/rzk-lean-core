import RzkCore.C1.Footprint

/-! Explicit C1 replay at one supplied level. These examples do not instantiate
a source scheme or invoke a conversion search. Hub #2349, #2180 and #1993. -/

namespace RzkCore.C1.Verify.LevelDecodingTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev rootBlock : Block 0 0 := .empty .top
private abbrev frame (u : Nat) (φ : Tope 0 := .top) : Block 0 1 :=
  (Block.empty φ).snoc (.universe u)
private abbrev code : Term 0 1 := .var (Fin.last 0)

private def frameProof (u : Nat) (φ : Tope 0 := .top) : Forest [.valid (frame u φ)] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def decoded (u : Nat) : Forest [.form (frame u) (.el u code)] :=
  .cons .elForm (.cons (.lookup (Fin.last 0)) (frameProof u) .nil) .nil

private theorem checkedVariable (u : Nat) : CheckedForm (frame u) (.el u code) :=
  verifyDecoding_sound (proof := frameProof u ::ᶠ decoded u) rfl

example (u : Nat) : HasType (frame u) code (.universe u) :=
  (checkedVariable u).derives.elTyping

example (u : Nat) : ∃ d, Decorated.erase d = (frameProof u ::ᶠ decoded u) :=
  (verifyDecoding_iff_decorated _).mp rfl

-- The identity has two term binders. The older variable remains the code
-- in the codomain, while the body selects the newly bound value.
private abbrev inner (u : Nat) : Binder IntervalExpr Tope (root 0 1) u u :=
  .mk (.el u code) (.el u (.var (0 : Fin 2)))

private abbrev outer (u : Nat) : Binder IntervalExpr Tope (root 0 0) (u + 1) (max u u) :=
  .mk (.universe u) (.pi (inner u))

private abbrev identity (u : Nat) : Term 0 0 := .lam (outer u) (.lam (inner u) (.var (Fin.last 1)))

private def identityProof (u : Nat) :
    Forest [.valid rootBlock, .typing rootBlock (identity u) (.pi (outer u))] :=
  let valid : Forest [.valid ((frame u).snoc (.el u code))] :=
    .cons .snoc (frameProof u ::ᶠ decoded u) .nil
  let product : Forest [.form (frame u) (.pi (inner u))] :=
    .cons .pi (decoded u ::ᶠ .cons .elForm (.cons (.lookup (0 : Fin 2)) valid .nil) .nil) .nil
  leaf .empty ::ᶠ .cons .lam
    (.cons .pi (leaf .universeForm ::ᶠ product) .nil ::ᶠ
      .cons .lam (product ::ᶠ .cons (.lookup (Fin.last 1)) valid .nil) .nil) .nil

#guard (verifyTyping (identityProof 0)).isSome
#guard (verifyTyping (identityProof 1)).isSome
example (u : Nat) : CheckedTyping rootBlock (identity u) (.pi (outer u)) :=
  verifyTyping_sound (proof := identityProof u) rfl

-- Insert U₀ as a code at U₁. The resulting decoding still forms at 1.
private abbrev quoted : Term 0 0 := .quote (.universe 0)

private theorem cut : TypedMap (frame 1) rootBlock (Substitution.single quoted) :=
  .single .empty (.quote .universe .universe)

example : CheckedForm rootBlock (.el 1 quoted) :=
  (checkedVariable 1).subst cut

private def compute {Γ : Block k n} {A : TypeAt k n u} (formed : Forest [.form Γ A]) :
    Forest [.typeEq Γ (.el u (.quote A)) A] :=
  let typing := Forest.cons .quote (formed ::ᶠ leaf .universeForm) .nil
  .cons .elQuote (.cons .elForm typing .nil ::ᶠ formed) .nil

private def computation : Forest [.typeEq rootBlock (.el 1 quoted) (.universe 0)] :=
  compute (leaf .universeForm)

#guard (Footprint.inspect ((leaf .empty : Forest [.valid rootBlock]) ::ᶠ computation)).targetLevel == 2
#guard (Footprint.inspect ((leaf .empty : Forest [.valid rootBlock]) ::ᶠ computation)).reserve == 3

example : CheckedTypeEq rootBlock (.el 1 quoted) (.universe 0) :=
  verifyTypeEq_sound (proof := leaf .empty ::ᶠ computation) rfl

-- The quoted type itself depends on the code variable. Transport the
-- checked equation through a genuine cut, preserving both occurrences.
example : CheckedTypeEq rootBlock (.el 1 (.quote (.el 1 quoted))) (.el 1 quoted) :=
  (verifyTypeEq_sound (proof := frameProof 1 ::ᶠ compute (decoded 1)) rfl).subst cut

-- Distinct codes can also be equal on a live face. Replay the beta step
-- at U₁ under El₁, then compose it with the exact decoding computation.
private abbrev codes : Binder IntervalExpr Tope (root 0 0) 2 2 :=
  .mk (.universe 1) (.universe 1)

private abbrev applied : Term 0 0 := .app codes (.lam codes code) quoted

private def codeProduct : Forest [.form rootBlock (.pi codes)] :=
  .cons .pi (leaf .universeForm ::ᶠ leaf .universeForm) .nil

private def codeTyping : Forest [.typing (frame 1) code (.universe 1)] :=
  .cons (.lookup (Fin.last 0)) (frameProof 1) .nil

private def quoteTyping {Γ : Block k n} (u : Nat) :
    Forest [.typing Γ (.quote (.universe u)) (.universe (u + 1))] :=
  .cons .quote (leaf .universeForm ::ᶠ leaf .universeForm) .nil

private def beta : Forest [.termEq rootBlock applied quoted (.universe 1)] :=
  .cons .piBeta (codeProduct ::ᶠ codeTyping ::ᶠ leaf .empty ::ᶠ quoteTyping 0) .nil

private def byApplication : Forest [.valid rootBlock,
    .typeEq rootBlock (.el 1 applied) (.universe 0)] :=
  let idTyping : Forest [.typing rootBlock (.lam codes code) (.pi codes)] :=
    .cons .lam (codeProduct ::ᶠ codeTyping) .nil
  let appliedTyping : Forest [.typing rootBlock applied (.universe 1)] :=
    .cons .app (leaf .empty ::ᶠ idTyping ::ᶠ quoteTyping 0) .nil
  leaf .empty ::ᶠ .cons .transType
    (.cons .elForm appliedTyping .nil ::ᶠ leaf .universeForm ::ᶠ
      .cons .elEq beta .nil ::ᶠ computation) .nil

example : CheckedTypeEq rootBlock (.el 1 applied) (.universe 0) :=
  verifyTypeEq_sound (proof := byApplication) rfl

-- Replaying a detour via the code raises the proof bound above the endpoint
-- bound. Counting only the final universe would miss the U₁ premise.
private def detour : Forest [.valid rootBlock, .typeEq rootBlock (.universe 0) (.universe 0)] :=
  leaf .empty ::ᶠ .cons .transType
    (leaf .universeForm ::ᶠ leaf .universeForm ::ᶠ
      .cons .symmType computation .nil ::ᶠ computation) .nil

#guard (verifyTypeEq detour).isSome
#guard (Footprint.inspect detour).targetLevel == 1
#guard (Footprint.inspect detour).proofLevel == 2
#guard (Footprint.inspect detour).reserve == 2

-- Both codes are well typed. The very same congruence using false-guard
-- equality is valid on the empty face and fails on the live face.
private def congruence (φ : Tope 0) : Forest [.valid (frame 1 φ),
    .typeEq (frame 1 φ) (.el 1 code) (.el 1 (.quote (.universe 0)))] :=
  let valid := frameProof 1 φ
  valid ::ᶠ .cons .elEq (.cons .falseTermEq
    (.cons (.lookup (Fin.last 0)) valid .nil ::ᶠ
     quoteTyping 0 ::ᶠ leaf .entails) .nil) .nil

#guard (verifyTypeEq (congruence .bot)).isSome
#guard (verifyTypeEq (congruence .top)).isNone
example : ¬ ∃ d, Decorated.erase d = congruence .top := by
  intro h
  exact Bool.noConfusion (show false = true from (verifyTypeEq_iff_decorated _).mpr h)

-- Even when El₁(quote₁ U₀) is derivable, verifyDecoding must reject a
-- supplied proof that hides a bad guard two universes up in a conversion.
private def viaConversion (φ : Tope 0) : Forest [.valid (Block.empty φ),
    .form (Block.empty φ) (.el 1 quoted)] :=
  let c : Term 0 0 := .quote (.universe 1)
  let eq : Forest [.typeEq (Block.empty φ) (.el 2 c) (.el 2 c)] :=
    .cons .elEq (.cons .falseTermEq
      (quoteTyping 1 ::ᶠ quoteTyping 1 ::ᶠ leaf .entails) .nil) .nil
  let step : Forest [.typeEq (Block.empty φ) (.el 2 c) (.universe 1)] :=
    compute (leaf .universeForm)
  let cv : Forest [.typeEq (Block.empty φ) (.universe 1) (.universe 1)] :=
    .cons .transType (leaf .universeForm ::ᶠ leaf .universeForm ::ᶠ
      .cons .symmType step .nil ::ᶠ
      .cons .transType (.cons .elForm (quoteTyping 1) .nil ::ᶠ leaf .universeForm ::ᶠ
        eq ::ᶠ step) .nil) .nil
  leaf .empty ::ᶠ .cons .elForm
    (.cons .convert (quoteTyping 0 ::ᶠ cv ::ᶠ leaf .universeForm) .nil) .nil

#guard (verifyDecoding (viaConversion .bot)).isSome
#guard (verifyDecoding (viaConversion .top)).isNone

-- These stale labels cannot even form indexed requests. In the last test
-- both endpoints are at level one, but the proposed right side is different.
example : True := by
  fail_if_success
    have _ := (Rule.quote : Rule [.form rootBlock (.universe 0), .form rootBlock (.universe 0)]
      (.typing rootBlock quoted (.universe 0)))
  fail_if_success
    have _ := (Rule.elForm : Rule [.typing rootBlock quoted (.universe 1)]
      (.form rootBlock (.el 0 quoted)))
  fail_if_success
    have _ := (Rule.elQuote :
      Rule [.form rootBlock (.el 1 quoted), .form rootBlock (.el 1 quoted)]
        (.typeEq rootBlock (.el 1 quoted) (.el 1 quoted)))
  trivial

#print axioms Form.elTyping
#print axioms CheckedTypeEq.subst
#print axioms Rule.sound
#print axioms verifyDecoding_sound
#print axioms verifyDecoding_complete
#print axioms verifyDecoding_iff_decorated
#print axioms verifyTypeEq_sound
#print axioms verifyTyping_sound

end RzkCore.C1.Verify.LevelDecodingTests
