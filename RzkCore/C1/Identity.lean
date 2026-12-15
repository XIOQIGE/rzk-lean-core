import RzkCore.C1.Judgment

/-! # Typed insertion and based identity elimination in a C1 directed root -/

namespace RzkCore.C1.Judgment

variable {k n carrierLevel motiveLevel : Nat} {Γ : Block k n}
  {A : TypeAt k n carrierLevel} {a d b e : Term k n}
  {N : TypeAt k (n + 2) motiveLevel}

theorem HasType.pathBinderForm (ha : HasType Γ a A) (hΓ : Valid Γ) :
    Form (Γ.snoc A) (pathBinder A a) := by
  have hy := (hΓ.snoc ha.formation).variable (Fin.last n)
  rw (config := { transparency := .default }) [Block.lookup_last] at hy
  exact .identity (ha.formation.weakenTerm A) (ha.weakenTerm A) hy

theorem HasType.identityReflexivity (ha : HasType Γ a A) :
    HasType Γ (.refl A a) (.identity A a a) :=
  .identityRefl (.identity ha.formation ha ha)

/-- Insert the endpoint under the path binder at its specialized declaration,
then insert the path in that actual prefix. -/
theorem TypedMap.insertPath (hΓ : Valid Γ) (ha : HasType Γ a A) (hb : HasType Γ b A)
    (he : HasType Γ e (.identity A a b)) :
    TypedMap ((Γ.snoc A).snoc (pathBinder A a)) Γ
      ((Substitution.single e).comp (Substitution.single b).bind) := by
  have lifted := (TypedMap.single hΓ hb).bind (ha.pathBinderForm hΓ)
  rw [pathBinder_single] at lifted
  exact (TypedMap.single hΓ he).comp lifted

theorem Form.instantiateMotive (hN : Form ((Γ.snoc A).snoc (pathBinder A a)) N)
    (hΓ : Valid Γ) (ha : HasType Γ a A) (hb : HasType Γ b A)
    (he : HasType Γ e (.identity A a b)) : Form Γ (instantiateMotive N b e) := by
  unfold Judgment.instantiateMotive
  rw (config := { transparency := .default }) [← Ty.subst_comp]
  exact hN.subst (TypedMap.insertPath hΓ ha hb he).openMap

theorem HasType.eliminateIdentity (hΓ : Valid Γ) (ha : HasType Γ a A)
    (hN : Form ((Γ.snoc A).snoc (pathBinder A a)) N)
    (hd : HasType Γ d (instantiateMotive N a (.refl A a)))
    (hb : HasType Γ b A) (he : HasType Γ e (.identity A a b)) :
    HasType Γ (.j A a N d b e) (instantiateMotive N b e) :=
  .j ha (ha.pathBinderForm hΓ) hN hd hb he (hN.instantiateMotive hΓ ha hb he)

/-- The root computation shares the same written carrier and base in the
eliminator, endpoint, and reflexivity annotation. -/
theorem TermEq.computeJ (hΓ : Valid Γ) (ha : HasType Γ a A)
    (hN : Form ((Γ.snoc A).snoc (pathBinder A a)) N)
    (hd : HasType Γ d (instantiateMotive N a (.refl A a))) :
    TermEq Γ (.j A a N d a (.refl A a)) d (instantiateMotive N a (.refl A a)) :=
  .jBeta (HasType.eliminateIdentity hΓ ha hN hd ha ha.identityReflexivity) hd

end RzkCore.C1.Judgment
