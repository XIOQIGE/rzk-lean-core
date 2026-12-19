import RzkSource.C1.FinalityComponents

/-!
# Exposing the actual component by two ordinary applications

Compute an application at the newest variable, even when the function
is given by a preceding equality. Keep both weakened annotations.
Apply the lemma twice to the checked forward map of #2365. This is
the ordinary part before directed β at a free coordinate.
-/

namespace RzkSource.C1.FinalityApplication

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (context withSection withArgument dom cod incoming
  outer inner term component body validArgument sectionCertificate)
open PlainHom (prepend)
local infixr:65 " ::ᶠ " => prepend

variable {k n u v : Nat} {Γ : Block k n} {A : TypeAt k n u}
  {B : TypeAt k (n + 1) v} {fn : Term k n} {t : Term k (n + 1)}

abbrev projection (k n : Nat) : RawMap k n k (n + 1) := Substitution.weakenTerm (root k n)

abbrev last (k n : Nat) : Term k (n + 1) := .var (Fin.last n)

def applyLast (A : TypeAt k n u) (B : TypeAt k (n + 1) v) (fn : Term k n) :
    Term k (n + 1) :=
  let p := projection k n
  .app (.mk (A.subst p) (B.subst p.bind)) (fn.subst p) (last k n)

/-- Lift the projection across the old binder, then replace its last
variable with the newly standing variable. Older variables are retained. -/
theorem cancel (k n : Nat) :
    (Substitution.single (last k n)).comp (projection k n).bind =
      Substitution.identity (root k (n + 1)) := by
  apply Environment.root_ext
  · exact ShapeTuple.id_comp _
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ((Substitution.single (last k n)).comp (projection k n).bind).variables
        (root k n).bound = .var (root k n).bound
      rw (config := { transparency := .default })
        [Substitution.variables_comp, Substitution.variables_bind_bound,
        Tm.subst_var, Substitution.variables_single_bound]
      rfl
    · change ((Substitution.single (last k n)).comp (projection k n).bind).variables
        ((root k n).earlier j) = .var ((root k n).earlier j)
      rw (config := { transparency := .default })
        [Substitution.variables_comp, Substitution.variables_bind_earlier]
      change ((Tm.var ((root k n).earlier j)).reindex (Rename.weakenTerm (root k (n+1)))).subst
        (Substitution.single (last k n)) = _
      rw (config := { transparency := .default })
        [Tm.reindex_var, Rename.variables_weakenTerm, Tm.subst_var,
        Substitution.variables_single_earlier]

theorem cancelTerm (t : Term k (n + 1)) :
    (t.subst (projection k n).bind).subst (Substitution.single (last k n)) = t := by
  rw (config := { transparency := .default }) [← Tm.subst_comp, cancel, Tm.subst_id]

theorem cancelType (B : TypeAt k (n + 1) v) :
    (B.subst (projection k n).bind).subst (Substitution.single (last k n)) = B := by
  rw (config := { transparency := .default }) [← Ty.subst_comp, cancel, Ty.subst_id]

private theorem dropLast (h : Valid Γ) (a : Form Γ A) :
    TypedMap Γ (Γ.snoc A) (projection k n) := by
  refine ⟨h, h.snoc a, ?_, fun i => (h.lookup i).weakenTerm A,
    fun i => (h.variable i).weakenTerm A⟩
  change Γ.guard.Entails (Γ.guard.subst (ShapeTuple.id k))
  rw (config := { transparency := .default }) [Tope.subst_id]
  exact fun _ _ hc => hc

/-- Application congruence keeps the original function on the left.
Only the right side is required to have the indicated lambda form. -/
theorem compute (e : CheckedTermEq Γ fn (.lam (.mk A B) t) (.pi (.mk A B)))
    (b : CheckedTyping (Γ.snoc A) t B) :
    CheckedTermEq (Γ.snoc A) (applyLast A B fn) t B := by
  have a := e.derives.typings.1.formation.piPremises.1
  let p := dropLast e.valid a
  have v := b.valid.variable (Fin.last n)
  rw (config := { transparency := .default }) [Block.lookup_last] at v
  have x : HasType (Γ.snoc A) (last k n) (A.subst (projection k n)) := v
  have weak : TermEq (Γ.snoc A) (fn.subst (projection k n))
      (.lam (.mk (A.subst (projection k n)) (B.subst (projection k n).bind))
        (t.subst (projection k n).bind))
      (.pi (.mk (A.subst (projection k n)) (B.subst (projection k n).bind))) :=
    (e.subst p).derives
  have left := TermEq.applyCongr b.valid weak (.refl x)
  have right := TermEq.computeLam weak.typings.2 (b.subst (p.bind a)).derives b.valid x
  have both := TermEq.trans left.typings.1 right.typings.2 left right
  rw (config := { transparency := .default }) [cancelTerm, cancelType] at both
  exact ⟨b.valid, both⟩

abbrev H (u v : Nat) : TypeAt 0 4 (max u v) := .extension (incoming u v 0 0)

abbrev exposed (u v : Nat) : Term 0 6 := .abs (component u v) (body u v)

def first (u v : Nat) : Term 0 5 :=
  applyLast (H u v) (.pi (inner u v)) (term u v)

def second (u v : Nat) : Term 0 6 :=
  applyLast (dom u 0 3) (.extension (component u v)) (first u v)

abbrev direct (u v : Nat) : List Goal :=
  [.valid (withArgument u v),
   .typing (withArgument u v) (exposed u v) (.extension (component u v))]

def bodyProof (u v start finish : Nat) : Forest (direct u v) :=
  validArgument u v ::ᶠ sectionCertificate u v start finish

/-- The same patch requests are passed to the full map and the section.
The second replay gives the body typing required by ordinary β. -/
def accept (u v start finish : Nat) : Bool :=
  (verifyTyping (FinalityComponents.certificate u v start finish)).isSome &&
    (verifyTyping (bodyProof u v start finish)).isSome

structure Result (u v : Nat) : Prop where
  applied : CheckedTermEq (withSection u v) (first u v) (.lam (inner u v) (exposed u v))
    (.pi (inner u v))
  componentAt : CheckedTermEq (withArgument u v) (second u v) (exposed u v)
    (.extension (component u v))

/-- Keep the composite on the left. Only the intermediate right side is
a literal lambda. Neither application is silently replaced by its body. -/
theorem sound {u v start finish : Nat} (ok : accept u v start finish = true) : Result u v := by
  obtain ⟨whole, part⟩ := Bool.and_eq_true_iff.mp ok
  have hs := FinalityComponents.checked_of_replay u v _ whole
  have ht := verifyTyping_sound (proof := bodyProof u v start finish) part
  have family : CheckedTyping (withSection u v) (.lam (inner u v) (exposed u v))
      (.pi (inner u v)) :=
    ⟨hs.valid.snoc hs.derives.formation.piPremises.1,
      .lam hs.derives.formation.piPremises.2 ht.derives⟩
  have s : CheckedTermEq (context u v) (term u v)
      (.lam (outer u v) (.lam (inner u v) (exposed u v))) (.pi (outer u v)) :=
    ⟨hs.valid, .refl hs.derives⟩
  have e : CheckedTermEq (withSection u v) (first u v) (.lam (inner u v) (exposed u v))
      (.pi (inner u v)) :=
    compute (A := H u v) (B := .pi (inner u v)) s family
  exact ⟨e, compute (A := dom u 0 3) (B := .extension (component u v)) e ht⟩

theorem replay (u v : Nat) : accept u v 0 1 = true := by
  -- The existing check covers the full map. Replay its actual body
  -- independently for the second premise of the computation.
  apply Bool.and_eq_true_iff.mpr
  refine ⟨FinalityComponents.replay u v, ?_⟩
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) : Result u v :=
  sound (replay u v)

end RzkSource.C1.FinalityApplication
