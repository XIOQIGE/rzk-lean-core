import RzkCore.C1.Judgment

/-!
# Typed insertion and based identity elimination in a C1 directed root

Phase III C1 specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, local rules (`judgments.md` L25),
structural §§2–4 and conversion §§1–2. In a valid directed root block `Γ`,
`Id_A(a, b)` forms at the level of `A` with reflexivity at `a`. For a motive `N`
of its own level in `Γ, y : A, p : Id_A(a, y)`, based `J` checks the branch at
`N[a, refl_A(a)]`, returns `N[b, e]` for `e : Id_A(a, b)`, and computes by `β`
only at the literally matching carrier, base point and reflexivity term.

`TypedMap.insertPath` builds the two-entry substitution across both binders by
lifting single endpoint insertion across `Id_A(a, y)`, specializing that
declaration to `Id_A(a, b)` via `pathBinder_single`, and composing with single
path insertion. General row congruence and dependent replacement remain in
Hub #1738. Executable replay of these rules is in `RzkCore.C1.Verify`.
-/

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

/-- Simultaneous raw environment inserting the endpoint and path across both binders. -/
abbrev pathInsertion (b e : Term k n) : RawMap k (n + 2) k n :=
  (Substitution.single e).comp (Substitution.single b).bind

theorem Ty.subst_pathInsertion (N : TypeAt k (n + 2) motiveLevel) (b e : Term k n) :
    N.subst (pathInsertion b e) = instantiateMotive N b e :=
  Ty.subst_comp N _ _

theorem pathInsertion_variables_earlier (b e : Term k n) (i : Fin n) :
    (pathInsertion b e).variables i.castSucc.castSucc = .var i := by
  change ((Substitution.single b).bind.variables ((root k (n + 1)).earlier ((root k n).earlier i))).subst
      (Substitution.single e) = .var i
  rw (config := { transparency := .default }) [Substitution.variables_bind_earlier,
    Substitution.variables_single_earlier, Tm.reindex_var, Rename.variables_weakenTerm,
    Tm.subst_var, Substitution.variables_single_earlier]

theorem pathInsertion_variables_endpoint (b e : Term k n) :
    (pathInsertion b e).variables (Fin.last n).castSucc = b := by
  change ((Substitution.single b).bind.variables ((root k (n + 1)).earlier (root k n).bound)).subst
      (Substitution.single e) = b
  rw (config := { transparency := .default }) [Substitution.variables_bind_earlier,
    Substitution.variables_single_bound, ← Tm.subst_ofRename, ← Tm.subst_comp]
  have proj : (Substitution.single e).comp (Substitution.weakenTerm (root k n)) =
      Substitution.identity (root k n) := by
    apply Environment.root_ext
    · exact ShapeTuple.id_comp _
    · intro i
      change ((Substitution.single e).comp (Substitution.weakenTerm (root k n))).variables i = .var i
      rw [Substitution.variables_comp]
      change (Tm.var ((root k n).earlier i)).subst (Substitution.single e) = _
      rw [Tm.subst_var, Substitution.variables_single_earlier]
  rw (config := { transparency := .default }) [proj, Tm.subst_id]

theorem pathInsertion_variables_path (b e : Term k n) :
    (pathInsertion b e).variables (Fin.last (n + 1)) = e := by
  change ((Substitution.single b).bind.variables (root k (n + 1)).bound).subst
      (Substitution.single e) = e
  rw (config := { transparency := .default }) [Substitution.variables_bind_bound,
    Tm.subst_var, Substitution.variables_single_bound]

/-- Insert the endpoint under the path binder at its specialized declaration,
then insert the path in that actual prefix. -/
theorem TypedMap.insertPath (hΓ : Valid Γ) (ha : HasType Γ a A) (hb : HasType Γ b A)
    (he : HasType Γ e (.identity A a b)) :
    TypedMap ((Γ.snoc A).snoc (pathBinder A a)) Γ (pathInsertion b e) := by
  have lifted := (TypedMap.single hΓ hb).bind (ha.pathBinderForm hΓ)
  rw [pathBinder_single] at lifted
  exact (TypedMap.single hΓ he).comp lifted

theorem Form.instantiateMotive (hN : Form ((Γ.snoc A).snoc (pathBinder A a)) N)
    (hΓ : Valid Γ) (ha : HasType Γ a A) (hb : HasType Γ b A)
    (he : HasType Γ e (.identity A a b)) : Form Γ (instantiateMotive N b e) := by
  rw [← Ty.subst_pathInsertion]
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
