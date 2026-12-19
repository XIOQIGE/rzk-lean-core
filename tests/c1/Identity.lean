import RzkCore.C1.Verify

namespace RzkCore.C1.Verify.IdentityTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def lineTyping (Γ : Block k n) (r : IntervalExpr k) :
    Forest [.typing Γ (.line r) .marked] :=
  .cons .line (leaf .marked) .nil

section MixedLevels

private abbrev origin : Block 0 0 := .empty .top
private abbrev carrier : TypeAt 0 0 1 := .universe 0
private abbrev code : Term 0 0 := .quote .unit
private abbrev motive : TypeAt 0 2 0 := .el 0 (.var (Fin.last 0).castSucc)
private abbrev motiveScope : Block 0 2 := (origin.snoc carrier).snoc (pathBinder carrier code)
private abbrev mixedJ : Term 0 0 := .j carrier code motive .star code (.refl carrier code)
private abbrev branchType : TypeAt 0 0 0 := .el 0 code

private def codeProof : Forest [.typing origin code carrier] :=
  .cons .quote (leaf .unit ::ᶠ leaf .universeForm) .nil

private def motiveScopeProof : Forest [.valid motiveScope] :=
  let yScope := origin.snoc carrier
  let yScopeProof : Forest [.valid yScope] := .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil
  let weakenedCode : Forest [.typing yScope (code.subst (Substitution.weakenTerm (root 0 0)))
      (.universe 0)] := .cons .quote (leaf .unit ::ᶠ leaf .universeForm) .nil
  let y : Forest [.typing yScope (.var (Fin.last 0)) (.universe 0)] :=
    .cons (.lookup (Fin.last 0)) yScopeProof .nil
  .cons .snoc (yScopeProof ::ᶠ
    .cons .identity (leaf .universeForm ::ᶠ weakenedCode ::ᶠ y) .nil) .nil

private def motiveProof : Forest [.form motiveScope motive] :=
  .cons .elForm (.cons (.lookup (Fin.last 0).castSucc) motiveScopeProof .nil) .nil

private def decodingProof : Forest [.typeEq origin branchType .unit] :=
  .cons .elQuote (.cons .elForm codeProof .nil ::ᶠ leaf .unit) .nil

private def starBranch : Forest [.typing origin .star branchType] :=
  .cons .convert (.cons .star (leaf .unit) .nil ::ᶠ .cons .symmType decodingProof .nil ::ᶠ
    .cons .elForm codeProof .nil) .nil

private def mixedTyping : Forest [.valid origin, .typing origin mixedJ branchType] :=
  leaf .empty ::ᶠ .cons .j (leaf .empty ::ᶠ codeProof ::ᶠ motiveProof ::ᶠ starBranch ::ᶠ
    codeProof ::ᶠ .cons .identityRefl codeProof .nil) .nil

private def mixedBeta : Forest [.valid origin, .termEq origin mixedJ .star branchType] :=
  leaf .empty ::ᶠ .cons .jBeta (leaf .empty ::ᶠ codeProof ::ᶠ motiveProof ::ᶠ starBranch) .nil

#guard (verifyTyping mixedTyping).isSome
#guard (verifyTermEq mixedBeta).isSome

example : CheckedTermEq origin mixedJ .star .unit := by
  have h := verifyTermEq_sound (proof := mixedBeta) rfl
  have beta : TermEq origin mixedJ .star branchType := h.derives
  have decode : TypeEq origin branchType .unit := (decodingProof.replay.get (by rfl)).down.1
  exact ⟨h.valid, .convert (.convert beta.typings.1 decode .unit) (.star .unit) beta decode⟩

-- Quote has level one at U₀, whereas the branch type El₀(quote₀(unit)) has level zero.
-- A code proof cannot occupy the branch position of an indexed J forest.
example : True := by
  fail_if_success
    have _ : Forest [.typing origin (.j carrier code motive code code (.refl carrier code))
        branchType] :=
      .cons .j (leaf .empty ::ᶠ codeProof ::ᶠ motiveProof ::ᶠ codeProof ::ᶠ codeProof ::ᶠ
        .cons .identityRefl codeProof .nil) .nil
  trivial

-- Even with arbitrary level-preserving conversions in the declarative rules,
-- the code term cannot type as a branch at the lower level zero.
private theorem quoteAndBranchControl {Γ : Block k n} {A : TypeAt k n level} {t : Term k n}
    (h : HasType Γ t A) :
    match (generalizing := false) t with
    | .quote (level := u) _ => level = u + 1
    | .j A a N d _ _ => HasType Γ d (instantiateMotive N a (.refl A a))
    | _ => True :=
  match h with
  | .quote _ _ => rfl
  | .j _ _ _ hd _ _ _ => hd
  | .convert ht _ _ => quoteAndBranchControl ht
  | .var .. | .star .. | .line .. | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .up .. | .down .. | .abs .. | .eval .. | .identityRefl .. => trivial
termination_by structural h

-- Even a chain of conversions cannot classify Uᵤ at its own level.
example {Γ : Block k n} (u : Nat) : ¬ HasType Γ (.quote (.universe u)) (.universe u) := by
  intro h
  have e : u + 1 = (u + 1) + 1 := quoteAndBranchControl h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) e

example : ¬ CheckedTyping origin (.j carrier code motive code code (.refl carrier code)) branchType := by
  intro h
  have hd := quoteAndBranchControl h.derives
  have levelEq : 0 = 1 := quoteAndBranchControl hd
  exact Nat.noConfusion levelEq

end MixedLevels

section NeutralPath

private abbrev emptyBlock : Block 0 0 := .empty .top
private abbrev w₀ (n : Nat) : Term 0 n := .line .zero
private abbrev endpointFrame : Block 0 1 := emptyBlock.snoc .marked
private abbrev pathFrame : Block 0 2 := endpointFrame.snoc (pathBinder .marked (w₀ 0))
private abbrev x : Term 0 2 := .var (Fin.last 0).castSucc
private abbrev q : Term 0 2 := .var (Fin.last 1)

private abbrev proofMotive (n : Nat) : TypeAt 0 (n + 2) 0 :=
  let P := (pathBinder .marked (w₀ n)).subst (Substitution.weakenTerm (root 0 (n + 1)))
  let p : Term 0 (n + 2) := .var (Fin.last (n + 1))
  .identity P p p

private abbrev proofBranch (n : Nat) : Term 0 n :=
  .refl (.identity .marked (w₀ n) (w₀ n)) (.refl .marked (w₀ n))

private abbrev neutralJ : Term 0 2 := .j .marked (w₀ 2) (proofMotive 2) (proofBranch 2) x q
private abbrev neutralResult : TypeAt 0 2 0 := .identity (.identity .marked (w₀ 2) x) q q

private def pathFrameProof {Γ : Block 0 n} (valid : Forest [.valid Γ]) :
    Forest [.valid ((Γ.snoc .marked).snoc (pathBinder .marked (w₀ n)))] :=
  let yScope := Γ.snoc (Ty.marked : TypeAt 0 n 0)
  let yScopeProof : Forest [.valid yScope] := .cons .snoc (valid ::ᶠ leaf .marked) .nil
  let y : Forest [.typing yScope (.var (Fin.last n)) .marked] := by
    have lookedUp : Forest [.typing (Γ.snoc .marked) (.var (Fin.last n))
        ((Γ.snoc .marked).lookup (Fin.last n)).type] :=
      .cons (.lookup (Fin.last n)) yScopeProof .nil
    rw (config := { transparency := .default }) [Block.lookup_last] at lookedUp
    exact lookedUp
  .cons .snoc (yScopeProof ::ᶠ
    .cons .identity (leaf .marked ::ᶠ lineTyping yScope .zero ::ᶠ y) .nil) .nil

private def proofMotiveForest (valid : Forest [.valid pathFrame]) :
    Forest [.form ((pathFrame.snoc .marked).snoc (pathBinder .marked (w₀ 2))) (proofMotive 2)] := by
  let frame := (pathFrame.snoc (Ty.marked : TypeAt 0 2 0)).snoc (pathBinder .marked (w₀ 2))
  let i := Fin.last 3
  let p : Forest [.typing frame (.var i) (frame.lookup i).type] :=
    .cons (.lookup i) (pathFrameProof valid) .nil
  let P : Forest [.form frame (frame.lookup i).type] :=
    .cons .identity (leaf .marked ::ᶠ lineTyping frame .zero ::ᶠ
      .cons (.lookup (Fin.last 2).castSucc) (pathFrameProof valid) .nil) .nil
  exact .cons .identity (P ::ᶠ p ::ᶠ p) .nil

private def neutralRequest : Forest [.valid pathFrame, .typing pathFrame neutralJ neutralResult] :=
  let valid := pathFrameProof (leaf (.empty (φ := .top)))
  let point := lineTyping pathFrame .zero
  let reflexivity : Forest [.typing pathFrame (.refl .marked (w₀ 2))
      (.identity .marked (w₀ 2) (w₀ 2))] := .cons .identityRefl point .nil
  valid ::ᶠ .cons .j (valid ::ᶠ point ::ᶠ proofMotiveForest valid ::ᶠ
    .cons .identityRefl reflexivity .nil ::ᶠ .cons (.lookup (Fin.last 0).castSucc) valid .nil ::ᶠ
    .cons (.lookup (Fin.last 1)) valid .nil) .nil

#guard (verifyTyping neutralRequest).isSome

-- Check the two-entry substitution component images explicitly.
example (b e : Term 0 1) :
    (pathInsertion b e).variables (Fin.last 0).castSucc.castSucc = .var (Fin.last 0) ∧
    (pathInsertion b e).variables (Fin.last 1).castSucc = b ∧
    (pathInsertion b e).variables (Fin.last 2) = e :=
  ⟨pathInsertion_variables_earlier b e (Fin.last 0),
    pathInsertion_variables_endpoint b e,
    pathInsertion_variables_path b e⟩

-- The substitution sends x to w(0) and keeps q as the actual path variable
-- at the specialized declaration Id_D(w(0),w(0)).
private abbrev specialized : Block 0 1 := emptyBlock.snoc (.identity .marked (w₀ 0) (w₀ 0))
private abbrev insertZero : RawMap 0 2 0 1 := (Substitution.single (w₀ 0)).bind
private abbrev p₀ : Term 0 1 := .var (Fin.last 0)
private abbrev specializedJ : Term 0 1 := .j .marked (w₀ 1) (proofMotive 1) (proofBranch 1) (w₀ 1) p₀
private abbrev specializedResult : TypeAt 0 1 0 := .identity (.identity .marked (w₀ 1) (w₀ 1)) p₀ p₀

private theorem specializeEndpoint : TypedMap pathFrame specialized insertZero := by
  have hw : HasType emptyBlock (w₀ 0) .marked := .line .marked
  have lifted := (TypedMap.single .empty hw).bind (hw.pathBinderForm .empty)
  rw [pathBinder_single] at lifted
  exact lifted

example : x.subst insertZero = w₀ 1 ∧ q.subst insertZero = p₀ := ⟨rfl, rfl⟩

example : CheckedTyping specialized specializedJ specializedResult :=
  (verifyTyping_sound (proof := neutralRequest) rfl).subst specializeEndpoint

-- Replay and transport beta on the p-dependent motive under nonidentity substitution.
private def proofBetaInPathFrame :
    Forest [.valid pathFrame,
      .termEq pathFrame
        (.j .marked (w₀ 2) (proofMotive 2) (proofBranch 2) (w₀ 2) (.refl .marked (w₀ 2)))
        (proofBranch 2)
        (.identity (.identity .marked (w₀ 2) (w₀ 2)) (.refl .marked (w₀ 2)) (.refl .marked (w₀ 2)))] :=
  let valid := pathFrameProof (leaf (.empty (φ := .top)))
  let point := lineTyping pathFrame .zero
  let reflexivity : Forest [.typing pathFrame (.refl .marked (w₀ 2))
      (.identity .marked (w₀ 2) (w₀ 2))] := .cons .identityRefl point .nil
  valid ::ᶠ .cons .jBeta (valid ::ᶠ point ::ᶠ proofMotiveForest valid ::ᶠ
    .cons .identityRefl reflexivity .nil) .nil

#guard (verifyTermEq proofBetaInPathFrame).isSome

example : CheckedTermEq specialized
    (.j .marked (w₀ 1) (proofMotive 1) (proofBranch 1) (w₀ 1) (.refl .marked (w₀ 1)))
    (proofBranch 1)
    (.identity (.identity .marked (w₀ 1) (w₀ 1)) (.refl .marked (w₀ 1)) (.refl .marked (w₀ 1))) :=
  (verifyTermEq_sound (proof := proofBetaInPathFrame) rfl).subst specializeEndpoint

-- The two endpoints now coincide, but a variable path still cannot index a beta node.
example : True := by
  fail_if_success
    have _ := (Rule.jBeta : Rule _ (.termEq specialized specializedJ (proofBranch 1) specializedResult))
  trivial

end NeutralPath

section BranchConversion

private abbrev i : IntervalExpr 1 := .coord 0
private abbrev guard : Tope 1 := .le i .zero
private abbrev base : Block 1 0 := .empty guard
private abbrev familyAt (n : Nat) (r : IntervalExpr 1) : TypeAt 1 n 0 := .family (.line r)
private abbrev live : Block 1 1 := base.snoc (familyAt 0 i)
private abbrev branch : Term 1 1 := .var (Fin.last 0)
private abbrev lineMotive : TypeAt 1 3 0 := .family (.var (Fin.last 1).castSucc)
private abbrev insertionPoint (stale : Bool) : IntervalExpr 1 := if stale then .one else .zero
private abbrev guardedJ (stale : Bool) : Term 1 1 :=
  let w : Term 1 1 := .line (insertionPoint stale)
  .j .marked w lineMotive branch w (.refl .marked w)

private def familyProof (Γ : Block 1 n) (r : IntervalExpr 1) : Forest [.form Γ (familyAt n r)] :=
  .cons .family (lineTyping Γ r) .nil

private def liveProof : Forest [.valid live] :=
  .cons .snoc (leaf .empty ::ᶠ familyProof base i) .nil

private def branchConversion (r : IntervalExpr 1) : Forest [.typing live branch (familyAt 1 r)] :=
  let comparison : Forest [.termEq live (.line i) (.line r) .marked] :=
    .cons .lineEq (lineTyping live i ::ᶠ lineTyping live r ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil
  let families : Forest [.typeEq live (familyAt 1 i) (familyAt 1 r)] :=
    .cons .familyEq (familyProof live i ::ᶠ familyProof live r ::ᶠ comparison) .nil
  .cons .convert (.cons (.lookup (Fin.last 0)) liveProof .nil ::ᶠ families ::ᶠ familyProof live r) .nil

private def guardedMotiveProof (r : IntervalExpr 1) :
    Forest [.form ((live.snoc .marked).snoc (pathBinder .marked (.line r))) lineMotive] :=
  let yScope := live.snoc (Ty.marked : TypeAt 1 1 0)
  let yScopeProof : Forest [.valid yScope] := .cons .snoc (liveProof ::ᶠ leaf .marked) .nil
  let y : Forest [.typing yScope (.var (Fin.last 1)) .marked] :=
    .cons (.lookup (Fin.last 1)) yScopeProof .nil
  let weakened : Forest [.typing yScope ((Tm.line r : Term 1 1).subst
      (Substitution.weakenTerm (root 1 1))) .marked] := by
    change Forest [.typing yScope (.line (r.subst (ShapeTuple.id 1))) .marked]
    rw (config := { transparency := .default }) [IntervalExpr.subst_id]
    exact lineTyping yScope r
  let pScopeProof : Forest [.valid (yScope.snoc (pathBinder .marked (.line r)))] :=
    .cons .snoc (yScopeProof ::ᶠ .cons .identity (leaf .marked ::ᶠ weakened ::ᶠ y) .nil) .nil
  .cons .family (.cons (.lookup (Fin.last 1).castSucc) pScopeProof .nil) .nil

private def guardedRequest (stale : Bool) :
    Forest [.valid live, .typing live (guardedJ stale) (familyAt 1 (insertionPoint stale))] := by
  let r := insertionPoint stale
  let w : Term 1 1 := .line r
  have instanceType : instantiateMotive lineMotive w (.refl .marked w) = familyAt 1 r := by
    cases stale <;> rfl
  rw [← instanceType]
  let point := lineTyping live r
  let converted : Forest [.typing live branch (instantiateMotive lineMotive w (.refl .marked w))] :=
    instanceType.symm ▸ branchConversion r
  exact liveProof ::ᶠ .cons .j (liveProof ::ᶠ point ::ᶠ guardedMotiveProof r ::ᶠ converted ::ᶠ
    point ::ᶠ .cons .identityRefl point .nil) .nil

-- Both instances form in a live guard, with the same conversion rule nodes.
-- The stale instance P(w(1)) reaches the negative reverse inequality test.
#guard !guard.checkEntails .bot
#guard (guardedMotiveProof .one).replay.isSome
#guard guard.checkEntails (.le i .zero) && guard.checkEntails (.le .zero i)
#guard guard.checkEntails (.le i .one) && !guard.checkEntails (.le .one i)
#guard (branchConversion .zero).replay.isSome
#guard (branchConversion .one).replay.isNone
#guard (verifyTyping (guardedRequest false)).isSome
#guard (verifyTyping (guardedRequest true)).isNone

end BranchConversion

#print axioms Form.identityPremises
#print axioms pathBinder_subst
#print axioms pathBinder_single
#print axioms instantiateMotive_subst
#print axioms Ty.subst_pathInsertion
#print axioms pathInsertion_variables_earlier
#print axioms pathInsertion_variables_endpoint
#print axioms pathInsertion_variables_path
#print axioms HasType.pathBinderForm
#print axioms HasType.identityReflexivity
#print axioms TypedMap.insertPath
#print axioms Form.instantiateMotive
#print axioms HasType.eliminateIdentity
#print axioms TermEq.computeJ
#print axioms CheckedTermEq.subst
#print axioms Rule.sound
#print axioms verifyTyping_sound
#print axioms verifyTermEq_sound
#print axioms verifyTermEq_iff_decorated

end RzkCore.C1.Verify.IdentityTests
