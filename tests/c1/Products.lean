import RzkCore.C1.Judgment

namespace RzkCore.C1.Judgment.ProductsTests

example : Form (Block.empty (.top : Tope 0))
    (show TypeAt 0 0 3 from .pi (.mk .unit (.universe 2))) :=
  .pi .unit .universe

private abbrev codeFamily (n : Nat) : Binder IntervalExpr Tope (root 0 n) 1 1 :=
  .mk (.universe 0) (.universe 0)

private abbrev frame : Block 0 2 :=
  ((Block.empty .top).snoc (.universe 0)).snoc (.pi (codeFamily 1))

private theorem frameValid : Valid frame :=
  .snoc (.snoc .empty .universe) (.pi .universe .universe)

private abbrev earlierCode : Term 0 2 := .var (Fin.last 0).castSucc
private abbrev family : Term 0 2 := .var (Fin.last 1)

private theorem familyTyping : HasType frame family (.pi (codeFamily 2)) :=
  frameValid.variable (Fin.last 1)

private theorem earlierCodeTyping : HasType frame earlierCode (.universe 0) :=
  frameValid.variable (Fin.last 0).castSucc

-- The neutral family and its argument are distinct declarations. Formation decodes
-- the application at the earlier code, preserving the exact annotated term.
example : CheckedForm frame (.el 0 (.app (codeFamily 2) family earlierCode)) :=
  ⟨frameValid, .el (familyTyping.apply frameValid earlierCodeTyping)⟩

example : CheckedTyping frame .star .unit :=
  ⟨frameValid, .star .unit⟩

private theorem argumentControl {Γ : Block k n} {A : TypeAt k n level} {t : Term k n}
    (h : HasType Γ t A) :
    match (generalizing := false) t with
    | .star => level = 0
    | .app (.mk domain _) _ a => HasType Γ a domain
    | _ => True :=
  match h with
  | .star _ => rfl
  | .app _ _ ha _ => ha
  | .convert ht _ _ => argumentControl ht
  | .var .. | .line .. | .quote .. | .lam .. | .pair .. | .fst .. | .snd ..
  | .up .. | .down .. | .abs .. | .eval .. | .identityRefl .. | .j .. => trivial
termination_by structural h

-- Implicit promotion of star cannot be recovered by a chain of conversions.
example {Γ : Block k n} : ¬ HasType Γ .star (.lift .unit) := by
  intro h
  exact Nat.succ_ne_zero 0 (argumentControl h)

-- Changing only the earlier argument to star breaks the application, including
-- derivations that follow it with conversion.
example : ¬ CheckedTyping frame (.app (codeFamily 2) family .star) (.universe 0) := by
  intro h
  have levelEq : 1 = 0 := argumentControl (argumentControl h.derives)
  exact Nat.noConfusion levelEq

private abbrev localIdentity (A : TypeAt 0 n 0) : Binder IntervalExpr Tope (root 0 n) 0 0 :=
  .mk A (A.subst (Substitution.weakenTerm (root 0 n)))

private abbrev decoded (n : Nat) : TypeAt 0 (n + 1) 0 :=
  .el 0 (.var (Fin.last n))

private abbrev varying (n : Nat) : Binder IntervalExpr Tope (root 0 n) 1 0 :=
  .mk (.universe 0) (.pi (localIdentity (decoded n)))

private abbrev identityBody (n : Nat) : Term 0 (n + 1) :=
  .lam (localIdentity (decoded n)) (.var (Fin.last (n + 1)))

private theorem identityTyping (hΓ : Valid (Γ : Block 0 n)) :
    HasType (Γ.snoc (.universe 0)) (identityBody n) (.pi (localIdentity (decoded n))) := by
  have hCode : Valid (Γ.snoc (.universe 0)) := .snoc hΓ .universe
  have hDecoded : Form (Γ.snoc (.universe 0)) (decoded n) := by
    have typed := hCode.variable (Fin.last n)
    rw (config := { transparency := .default }) [Block.lookup_last] at typed
    exact .el typed
  refine .lam (.pi hDecoded (hDecoded.weakenTerm _)) ?_
  have typed := (hCode.snoc hDecoded).variable (Fin.last (n + 1))
  rw (config := { transparency := .default }) [Block.lookup_last] at typed
  exact typed

private theorem varyingFormation (hΓ : Valid (Γ : Block 0 n)) :
    Form Γ (.pi (varying n)) :=
  .pi .universe (identityTyping hΓ).formation

private abbrev withCode : Block 0 3 := frame.snoc (.universe 0)
private abbrev newCode : Term 0 3 := .var (Fin.last 2)

private theorem withCodeValid : Valid withCode := .snoc frameValid .universe

private theorem replacement : TypedMap withCode frame (Substitution.single earlierCode) :=
  .single frameValid earlierCodeTyping

example : CheckedForm frame (.el 0 (.app (codeFamily 2) family earlierCode)) := by
  let newFamily : Term 0 3 := .var (Fin.last 1).castSucc
  have hFamily : HasType withCode newFamily (.pi (codeFamily 3)) :=
    withCodeValid.variable (Fin.last 1).castSucc
  have hCode := hFamily.apply withCodeValid (withCodeValid.variable (Fin.last 2))
  have hDecoded : CheckedForm withCode (.el 0 (.app (codeFamily 3) newFamily newCode)) :=
    ⟨withCodeValid, .el hCode⟩
  exact hDecoded.subst replacement

private theorem varyingBeta : CheckedTermEq withCode
    (.app (varying 3) (.lam (varying 3) (identityBody 3)) newCode)
    (.lam (localIdentity (.el 0 newCode)) (.var (Fin.last 3)))
    (.pi (localIdentity (.el 0 newCode))) := by
  have hb := identityTyping withCodeValid
  have hLam : HasType withCode (.lam (varying 3) (identityBody 3)) (.pi (varying 3)) :=
    .lam (varyingFormation withCodeValid) hb
  exact ⟨withCodeValid, TermEq.computeLam hLam hb withCodeValid
    (withCodeValid.variable (Fin.last 2))⟩

-- Replacing the last code by the earlier one changes the actual beta result
-- type from the identity product on El₀(newCode) to the one on El₀(earlierCode).
example : CheckedTermEq frame
    (.app (varying 2) (.lam (varying 2) (identityBody 2)) earlierCode)
    (.lam (localIdentity (.el 0 earlierCode)) (.var (Fin.last 2)))
    (.pi (localIdentity (.el 0 earlierCode))) :=
  varyingBeta.subst replacement

-- In the source scope, the two arguments yield distinct domain annotations.
example :
    (Ty.pi (localIdentity (decoded 3))).subst (Substitution.single newCode) ≠
    (Ty.pi (localIdentity (decoded 3))).subst
      (Substitution.single (Tm.var (scope := root 0 3) (Fin.last 0).castSucc.castSucc)) := by
  intro same
  let domainCodeIndex : {level : Nat} → TypeAt 0 3 level → Option (Fin 3)
    | _, .pi (.mk (.el _ (.var i)) _) => some i
    | _, _ => none
  exact (by decide : some (Fin.last 2) ≠ some (Fin.last 0).castSucc.castSucc)
    (congrArg domainCodeIndex same)

end RzkCore.C1.Judgment.ProductsTests
