import RzkCore.C1.Levels

/-!
# Applying a function-valued endpoint (#2361)

The open fragment of Examples 0.1 F uses A, B : U₀, b : El B, f : El A → El B,
a : El A and a neutral section η from f to λ _. b. Both endpoint computations
are by forcing. No extensionality or contraction assumption is used.
-/

namespace RzkCore.C1.Verify.EndpointApplicationTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def varAt {Γ : Block k n} (h : Forest [.valid Γ]) (i : Fin n) :
    Forest [.typing Γ (.var i) (Γ.lookup i).type] :=
  .cons (.lookup i) h .nil

private abbrev dom (k n : Nat) : TypeAt k (n + 2) 0 := .el 0 (.var (⟨0, by omega⟩ : Fin (n + 2)))
private abbrev cod (k n : Nat) : TypeAt k (n + 2) 0 := .el 0 (.var (⟨1, by omega⟩ : Fin (n + 2)))
private abbrev arr (k n : Nat) : Binder IntervalExpr Tope (root k (n + 2)) 0 0 :=
  .mk (dom k n) (cod k (n + 1))
private abbrev b (k n : Nat) : Term k (n + 3) := .var (⟨2, by omega⟩ : Fin (n + 3))
private abbrev f (k n : Nat) : Term k (n + 4) := .var (⟨3, by omega⟩ : Fin (n + 4))
private abbrev constB (k n : Nat) : Term k (n + 3) :=
  .lam (arr k (n + 1)) (b k (n + 1))

private abbrev codes : Block 0 2 := ((Block.empty .top).snoc (.universe 0)).snoc (.universe 0)
private abbrev point := codes.snoc (cod 0 0)
private abbrev maps := point.snoc (.pi (arr 0 1))
private abbrev base := maps.snoc (dom 0 2)

private def validCodes : Forest [.valid codes] :=
  .cons .snoc (.cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil ::ᶠ leaf .universeForm) .nil

private def validPoint : Forest [.valid point] :=
  .cons .snoc (validCodes ::ᶠ .cons .elForm (varAt validCodes 1) .nil) .nil

private def validMaps : Forest [.valid maps] :=
  let A : Forest [.form point (dom 0 1)] := .cons .elForm (varAt validPoint 0) .nil
  let Δ : Forest [.valid (point.snoc (dom 0 1))] := .cons .snoc (validPoint ::ᶠ A) .nil
  let B : Forest [.form (point.snoc (dom 0 1)) (cod 0 2)] := .cons .elForm (varAt Δ 1) .nil
  .cons .snoc (validPoint ::ᶠ .cons .pi (A ::ᶠ B) .nil) .nil

private def validBase : Forest [.valid base] :=
  .cons .snoc (validMaps ::ᶠ .cons .elForm (varAt validMaps 0) .nil) .nil

private abbrev i : IntervalExpr 1 := .coord 0
private abbrev left : Tope 1 := .le i .zero
private abbrev right : Tope 1 := .le .one i

private abbrev path (ψ : Tope 1) (n : Nat) : Label 0 (n + 4) 1 0 :=
  .mk 1 ψ (.pi (arr 1 (n + 2)))
    (.cons left (f 1 n) (.cons right (constB 1 (n + 1)) .nil)) .plain

private abbrev domain (ψ : Tope 1) := base.domain 1 ψ

private def validDomain (ψ : Tope 1) : Forest [.valid (domain ψ)] :=
  .cons .domain validBase .nil

-- The same two codes are available in the domain and both of its faces.
private abbrev localBase (φ : Tope 1) : Block 1 5 := { domain .top with guard := φ }

private def product {φ : Tope 1} (h : Forest [.valid (localBase φ)]) :
    Forest [.form (localBase φ) (.pi (arr 1 3))] :=
  let A : Forest [.form (localBase φ) (dom 1 3)] := .cons .elForm (varAt h 0) .nil
  let Δ : Forest [.valid ((localBase φ).snoc (dom 1 3))] := .cons .snoc (h ::ᶠ A) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt Δ 1) .nil) .nil

private def constTyping {φ : Tope 1} (h : Forest [.valid (localBase φ)]) :
    Forest [.typing (localBase φ) (constB 1 2) (.pi (arr 1 3))] :=
  let A : Forest [.form (localBase φ) (dom 1 3)] := .cons .elForm (varAt h 0) .nil
  let Δ : Forest [.valid ((localBase φ).snoc (dom 1 3))] := .cons .snoc (h ::ᶠ A) .nil
  .cons .lam (product h ::ᶠ varAt Δ 2) .nil

private def onFace {Γ : Block k n} (h : Forest [.valid Γ]) (φ : Tope k) :
    Forest [.valid (Γ.restrict φ)] := .cons .restrict h .nil

private def pathForm (ψ : Tope 1) : Forest [.form base (.extension (path ψ 1))] :=
  let h := validDomain ψ
  let onLeft := onFace h left
  let onRight := onFace h right
  let both := onFace onLeft right
  let Δ := ((domain ψ).restrict left).restrict right
  let agree : Forest [.termEq Δ (f 1 1) (constB 1 2) (.pi (arr 1 3))] :=
    .cons .falseTermEq (varAt both 3 ::ᶠ constTyping both ::ᶠ leaf .entails) .nil
  .cons .extension
    (product h ::ᶠ
      .cons .typesCons (varAt onLeft 3 ::ᶠ .cons .typesCons
        (constTyping onRight ::ᶠ leaf .typesNil) .nil) .nil ::ᶠ
      .cons .overlapsCons (.cons .rowCons (agree ::ᶠ leaf .rowNil) .nil ::ᶠ
        .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil ::ᶠ
      leaf .plain) .nil

private abbrev ctx (ψ : Tope 1) := base.snoc (.extension (path ψ 1))
private abbrev η : Term 0 6 := .var (5 : Fin 6)
private abbrev a : Term 0 6 := .var (4 : Fin 6)
private abbrev atPoint (r : IntervalExpr 0) : ShapeTuple 0 1 := fun _ => r

private def validCtx (ψ : Tope 1) : Forest [.valid (ctx ψ)] :=
  .cons .snoc (validBase ::ᶠ pathForm ψ) .nil

private def forceLeft (ψ : Tope 1) (r : IntervalExpr 0) (request : Nat) :
    Forest [.forcedInstance (ctx ψ) (path ψ 2) η (atPoint r) request (f 0 2) (.pi (arr 0 4))] :=
  let h := validCtx ψ
  .cons (.forceInstance (k := 0) (arity := 1) (face := left) (value := f 1 2) 0)
    (h ::ᶠ varAt h 5 ::ᶠ leaf .entails ::ᶠ leaf .patchFirst ::ᶠ leaf .entails ::ᶠ
      leaf .index) .nil

private def forceRight (ψ : Tope 1) (r : IntervalExpr 0) (request : Nat) :
    Forest [.forcedInstance (ctx ψ) (path ψ 2) η (atPoint r) request (constB 0 3) (.pi (arr 0 4))] :=
  let h := validCtx ψ
  .cons (.forceInstance (k := 0) (arity := 1) (face := right) (value := constB 1 3) 1)
    (h ::ᶠ varAt h 5 ::ᶠ leaf .entails ::ᶠ .cons .patchNext (leaf .patchFirst) .nil ::ᶠ
      leaf .entails ::ᶠ leaf .index) .nil

#guard !(ctx .top).guard.checkEntails .bot
#guard !((domain .top).restrict left).guard.checkEntails .bot
#guard !((domain .top).restrict right).guard.checkEntails .bot
#guard (((domain .top).restrict left).restrict right).guard.checkEntails .bot
#guard (verifyForcedInstance (forceLeft .top .zero 0)).isSome
#guard (verifyForcedInstance (forceRight .top .one 1)).isSome
#guard (verifyForcedInstance (forceRight .top .zero 1)).isNone
#guard (verifyForcedInstance (forceLeft .top .one 0)).isNone
#guard (verifyForcedInstance (forceLeft .top .zero 1)).isNone
-- The right face still holds at 1. Changing only the domain can reject the tuple.
#guard (verifyForcedInstance (forceRight right .one 1)).isSome
#guard (verifyForcedInstance (forceRight left .one 1)).isNone

private abbrev Γ := ctx .top
private abbrev observe (r : IntervalExpr 0) : Term 0 6 :=
  .app (arr 0 4) (.eval (path .top 2) η (atPoint r)) a

private def argRefl : Forest [.termEq Γ a a (dom 0 4)] :=
  .cons .reflTerm (varAt (validCtx .top) 4) .nil

private def appliedLeft (r : IntervalExpr 0) (request : Nat) :
    Forest [.valid Γ, .termEq Γ (observe r) (.app (arr 0 4) (f 0 2) a) (cod 0 4)] :=
  let h := validCtx .top
  h ::ᶠ .cons .appEq
    (h ::ᶠ .cons .instanceEquation (forceLeft .top r request) .nil ::ᶠ argRefl) .nil

private def constBeta : Forest [.termEq Γ (.app (arr 0 4) (constB 0 3) a) (b 0 3) (cod 0 4)] :=
  let h := validCtx .top
  let A : Forest [.form Γ (dom 0 4)] := .cons .elForm (varAt h 0) .nil
  let Δ : Forest [.valid (Γ.snoc (dom 0 4))] := .cons .snoc (h ::ᶠ A) .nil
  let B : Forest [.form (Γ.snoc (dom 0 4)) (cod 0 5)] := .cons .elForm (varAt Δ 1) .nil
  .cons .piBeta (.cons .pi (A ::ᶠ B) .nil ::ᶠ varAt Δ 2 ::ᶠ h ::ᶠ varAt h 4) .nil

private def appliedRight (r : IntervalExpr 0) (request : Nat) :
    Forest [.valid Γ, .termEq Γ (observe r) (b 0 3) (cod 0 4)] :=
  let h := validCtx .top
  let step : Forest [.termEq Γ (observe r) (.app (arr 0 4) (constB 0 3) a) (cod 0 4)] :=
    .cons .appEq (h ::ᶠ .cons .instanceEquation (forceRight .top r request) .nil ::ᶠ argRefl) .nil
  h ::ᶠ .cons .transTerm (step ::ᶠ constBeta) .nil

#guard (verifyTermEq (appliedLeft .zero 0)).isSome
#guard (verifyTermEq (appliedRight .one 1)).isSome
#guard (verifyTermEq (appliedLeft .one 0)).isNone
#guard (verifyTermEq (appliedRight .zero 1)).isNone
#guard (verifyTermEq (appliedRight .one 0)).isNone

-- Keep both argument and function fixed but change the domain recorded
-- by the right application alone. The original proof has no such annotation.
example : True := by
  fail_if_success
    have _ : Forest [.valid Γ, .termEq Γ (observe .zero)
        (.app (.mk (cod 0 4) (cod 0 5)) (f 0 2) a) (cod 0 4)] :=
      appliedLeft .zero 0
  trivial

private theorem endpointZero :
    CheckedTermEq Γ (observe .zero) (.app (arr 0 4) (f 0 2) a) (cod 0 4) :=
  verifyTermEq_sound (proof := appliedLeft .zero 0) rfl

private theorem endpointOne : CheckedTermEq Γ (observe .one) (b 0 3) (cod 0 4) :=
  verifyTermEq_sound (proof := appliedRight .one 1) rfl

example : ¬ ∃ d, Decorated.erase d = appliedRight .one 0 := by
  rw [← verifyTermEq_iff_decorated]
  decide +kernel

-- A dependent function p : Π x:D, P(x). A true argument equation under
-- i ≤ 0 transports the second result from P(w(0)) to P(w(i)).
private abbrev familyBinder : Binder IntervalExpr Tope (root 1 0) 0 0 :=
  .mk .marked (.family (.var (0 : Fin 1)))
private abbrev familyBinder' : Binder IntervalExpr Tope (root 1 1) 0 0 :=
  .mk .marked (.family (.var (1 : Fin 2)))
private abbrev familyCtx (φ : Tope 1) : Block 1 1 :=
  (Block.empty φ).snoc (.pi familyBinder)
private abbrev applyP (r : IntervalExpr 1) : Term 1 1 :=
  .app familyBinder' (.var (0 : Fin 1)) (.line r)

private def dependent (φ : Tope 1) (r : IntervalExpr 1) : Forest [.valid (familyCtx φ),
    .termEq (familyCtx φ) (applyP i) (applyP r) (.family (.line i))] :=
  let Δ := (Block.empty φ).snoc (.marked : TypeAt 1 0 0)
  let hΔ : Forest [.valid Δ] := .cons .snoc (leaf .empty ::ᶠ leaf .marked) .nil
  let B : Forest [.form Δ (.family (.var (0 : Fin 1)))] :=
    .cons .family (varAt hΔ 0) .nil
  let h : Forest [.valid (familyCtx φ)] :=
    .cons .snoc (leaf .empty ::ᶠ .cons .pi (leaf .marked ::ᶠ B) .nil) .nil
  let line (t : IntervalExpr 1) : Forest [.typing (familyCtx φ) (.line t) .marked] :=
    .cons .line (leaf .marked) .nil
  let eq : Forest [.termEq (familyCtx φ) (.line i) (.line r) .marked] :=
    .cons .lineEq (line i ::ᶠ line r ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil
  h ::ᶠ .cons .appEq (h ::ᶠ .cons .reflTerm (varAt h 0) .nil ::ᶠ eq) .nil

#guard !(familyCtx left).guard.checkEntails .bot
#guard (verifyTermEq (dependent left .zero)).isSome
#guard (verifyTermEq (dependent .top .zero)).isNone
#guard (verifyTermEq (dependent .top i)).isSome
#guard (verifyTermEq (dependent left .one)).isNone

private theorem depEq :
    CheckedTermEq (familyCtx left) (applyP i) (applyP .zero) (.family (.line i)) :=
  verifyTermEq_sound (proof := dependent left .zero) rfl

example : CheckedTyping (familyCtx left) (applyP .zero) (.family (.line i)) :=
  depEq.typings.2

-- Substitute the zero coordinate through the right conversion and both arguments.
example : CheckedTermEq (familyCtx .top) (applyP .zero) (applyP .zero) (.family (.line .zero)) :=
  depEq.subst (.onShapes depEq.valid (fun _ => (.zero : IntervalExpr 1)) .top
    ((Tope.checkEntails_eq_true_iff _ _).mp rfl))

-- The right instance is convertible, but it cannot silently replace the left
-- common type in this indexed certificate.
example : True := by
  fail_if_success
    have _ : Forest [.valid (familyCtx left),
        .termEq (familyCtx left) (applyP i) (applyP .zero) (.family (.line .zero))] :=
      dependent left .zero
  trivial

-- A level-2 Π with a shape-dependent codomain and patch term. Both patches
-- agree everywhere. A stale request for the other occurrence must still fail.
private abbrev highBinder (n : Nat) (r : IntervalExpr k) :
    Binder IntervalExpr Tope (root k n) 2 0 :=
  .mk (.universe 1) (.identity .marked (.line r) (.line r))
private abbrev highValue (n : Nat) (r : IntervalExpr k) : Term k n :=
  .lam (highBinder n r) (.refl .marked (.line r))
private abbrev highLabel (n : Nat) : Label 0 n 1 2 :=
  .mk 1 .top (.pi (highBinder n i))
    (.cons .top (highValue n i) (.cons .top (highValue n i) .nil)) .plain
private abbrev highRoot : Block 0 0 := .empty .top
private abbrev highCtx := highRoot.snoc (.extension (highLabel 0))

private def highForm (Δ : Block 1 0) : Forest [.form Δ (.pi (highBinder 0 i))] :=
  let line : Forest [.typing (Δ.snoc (.universe 1)) (.line i) .marked] :=
    .cons .line (leaf .marked) .nil
  .cons .pi (leaf .universeForm ::ᶠ
    .cons .identity (leaf .marked ::ᶠ line ::ᶠ line) .nil) .nil

private def highTyping (Δ : Block 1 0) :
    Forest [.typing Δ (highValue 0 i) (.pi (highBinder 0 i))] :=
  .cons .lam (highForm Δ ::ᶠ
    .cons .identityRefl (.cons .line (leaf .marked) .nil) .nil) .nil

private def validHigh : Forest [.valid highCtx] :=
  let Δ := highRoot.domain 1 .top
  let face := highTyping (Δ.restrict .top)
  let both := highTyping ((Δ.restrict .top).restrict .top)
  let label : Forest [.form highRoot (.extension (highLabel 0))] :=
    .cons .extension
      (highForm Δ ::ᶠ
        .cons .typesCons (face ::ᶠ .cons .typesCons (face ::ᶠ leaf .typesNil) .nil) .nil ::ᶠ
        .cons .overlapsCons
          (.cons .rowCons (.cons .reflTerm both .nil ::ᶠ leaf .rowNil) .nil ::ᶠ
            .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil ::ᶠ
        leaf .plain) .nil
  .cons .snoc (leaf .empty ::ᶠ label) .nil

private def high (r : IntervalExpr 0) (request : Nat) :
    Forest [.forcedInstance highCtx (highLabel 1) (.var (0 : Fin 1)) (atPoint r)
      request (highValue 1 r) (.pi (highBinder 1 r))] :=
  .cons (.forceInstance (k := 0) (arity := 1) (face := .top) (value := highValue 1 i) 1)
    (validHigh ::ᶠ varAt validHigh 0 ::ᶠ leaf .entails ::ᶠ
      .cons .patchNext (leaf .patchFirst) .nil ::ᶠ leaf .entails ::ᶠ leaf .index) .nil

#guard (verifyForcedInstance (high .zero 1)).isSome
#guard (verifyForcedInstance (high .one 1)).isSome
#guard (verifyForcedInstance (high .one 0)).isNone
#guard (Footprint.inspect (high .one 1)).targetLevel == 2
#guard (Footprint.inspect (high .one 1)).proofLevel == 2
#guard Levels.requiredHeight (Footprint.inspect (high .one 1)) == 3

private theorem highOne : ForcedAt highCtx (highLabel 1) (.var (0 : Fin 1))
    (atPoint .one) 1 (highValue 1 .one) (.pi (highBinder 1 .one)) :=
  verifyForcedInstance_sound (proof := high .one 1) rfl

example : True := by
  fail_if_success
    have _ : Forest [.forcedInstance highCtx (highLabel 1) (.var (0 : Fin 1)) (atPoint .one)
        1 (highValue 1 .zero) (.pi (highBinder 1 .one))] := high .one 1
  fail_if_success
    have _ : Forest [.forcedInstance highCtx (highLabel 1) (.var (0 : Fin 1)) (atPoint .one)
        1 (highValue 1 .one) (.pi (highBinder 1 .zero))] := high .one 1
  trivial

-- Take U₀ quoted at level 1 as the argument of this level-2 product.
private abbrev code : Term 0 1 := .quote (.universe 0)
private abbrev highUse (r : IntervalExpr 0) : Term 0 1 :=
  .app (highBinder 1 r) (.eval (highLabel 1) (.var (0 : Fin 1)) (atPoint r)) code

private def highApplied (r : IntervalExpr 0) (request : Nat) :
    Forest [.valid highCtx, .termEq highCtx (highUse r)
      (.app (highBinder 1 r) (highValue 1 r) code)
      ((.identity .marked (.line r) (.line r) : TypeAt 0 2 0).subst (Substitution.single code))] :=
  let arg : Forest [.typing highCtx code (.universe 1)] :=
    .cons .quote (leaf .universeForm ::ᶠ leaf .universeForm) .nil
  validHigh ::ᶠ .cons .appEq (validHigh ::ᶠ .cons .instanceEquation (high r request) .nil ::ᶠ
    .cons .reflTerm arg .nil) .nil

#guard (verifyTermEq (highApplied .one 1)).isSome
#guard (verifyTermEq (highApplied .one 0)).isNone

example : CheckedTermEq highCtx (highUse .one) (.app (highBinder 1 .one) (highValue 1 .one) code)
    (.identity .marked (.line .one) (.line .one)) :=
  verifyTermEq_sound (proof := highApplied .one 1) rfl

-- In the top request the selected value is checked in the one-coordinate
-- right face. The inserted value and type return to the ambient block.
private def rightScopes :=
  (Footprint.occurrenceAt [] 0 (forceRight .top .one 1) [0]).map (·.scopes)

private def onRight (s : Footprint.ScopedFields) : Bool :=
  if h : 0 < s.coords then
    s.block.any fun Δ => Δ.guard.checkEntails (.le .one (.coord ⟨0, h⟩)) &&
      !(Δ.guard.checkEntails .bot)
  else false

#guard rightScopes.any (fun scopes => scopes.map (·.coords) == [0, 1, 0])
#guard rightScopes.any (fun scopes => scopes[1]?.any onRight)
#guard rightScopes.any (fun scopes => scopes[1]?.any (fun s => s.seeds.contains 2))
#guard rightScopes.any (fun scopes => scopes[2]?.any (fun s =>
  s.block.isSome && s.seeds.contains 2 && s.seeds.contains 0 && s.seeds.contains 1))

-- A bad second step of transitivity fails even though b ≡ b by reflexivity.
private def chain (empty : Bool) :
    Forest [.valid Γ, .termEq Γ (observe .one) (b 0 3) (cod 0 4)] :=
  let h := validCtx .top
  let hb := varAt h 2
  let same : Forest [.termEq Γ (b 0 3) (b 0 3) (cod 0 4)] :=
    if empty then .cons .falseTermEq (hb ::ᶠ hb ::ᶠ leaf .entails) .nil
    else .cons .reflTerm hb .nil
  match appliedRight .one 1 with
  | .cons _ _ step => h ::ᶠ .cons .transTerm (step ::ᶠ same) .nil

#guard (verifyTermEq (chain false)).isSome
#guard (verifyTermEq (chain true)).isNone

#print axioms TermEq.applyCongr
#print axioms TermEq.forcePatch
#print axioms TermEq.subst
#print axioms CheckedTermEq.subst
#print axioms Rule.sound
#print axioms verifyForcedInstance_sound
#print axioms verifyForcedInstance_iff_decorated
#print axioms verifyTermEq_sound
#print axioms verifyTermEq_iff_decorated
#print axioms endpointZero
#print axioms endpointOne
#print axioms depEq
#print axioms highOne

end RzkCore.C1.Verify.EndpointApplicationTests
