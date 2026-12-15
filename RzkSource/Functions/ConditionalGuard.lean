import RzkCore.FullVerify
import RzkCore.IntervalOrderSearch

/-!
# Conditional order guards at resolved shape applications

Split one selected top-level disjunction of directed inequalities. Each
branch prepends its own assumption, retaining the entire ambient context.
The search uses only the finite interval-order graphs of the two branches.
-/

namespace RzkSource.Functions.ConditionalGuard
open RzkCore

inductive SearchError where
  | unsupportedGoal
  | unsupportedSplit
  | leftSearchFailed
  | rightSearchFailed
  deriving DecidableEq, Repr

/-- Search for an order certificate in both branches of the selected split.
A branch failure is a failure of interval graph search in that context. -/
def search (Ξ : CubeCtx) (Φ : TopeCtx) (i : Nat) (goal : Tope) :
    Except SearchError TopeCert :=
  match Φ[i]?, goal with
  | some (.disj (.le a b) (.le c d)), .le r s =>
      let P := Tope.le a b
      let Q := Tope.le c d
      match IntervalOrderSearch.search Ξ (P :: Φ) (.le r s) with
      | none => .error .leftSearchFailed
      | some cP =>
          match IntervalOrderSearch.search Ξ (Q :: Φ) (.le r s) with
          | none => .error .rightSearchFailed
          | some cQ => .ok (.disjElim P Q (.assume i) cP cQ)
  | _, .le .. => .error .unsupportedSplit
  | _, _ => .error .unsupportedGoal

private theorem verify_split {Ξ : CubeCtx} {Φ : TopeCtx} {i : Nat} {P Q goal : Tope}
    {cP cQ : TopeCert} (hi : Φ[i]? = some (.disj P Q))
    (hP : verifyTopeCert Ξ (P :: Φ) cP goal = true)
    (hQ : verifyTopeCert Ξ (Q :: Φ) cQ goal = true) :
    verifyTopeCert Ξ Φ (.disjElim P Q (.assume i) cP cQ) goal = true := by
  have hgoal := (verifyTopeCert_sorted hP).2
  unfold verifyTopeCert at hP hQ ⊢
  rw [Bool.and_eq_true] at hP hQ ⊢
  have hΦ : Φ.all (Tope.checkScope Ξ) = true := by
    have h := hP.1
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact h.2
  have hsplit := List.all_eq_true.mp hΦ (.disj P Q) (List.mem_of_getElem? hi)
  refine ⟨hΦ, ?_⟩
  change (goal.checkScope Ξ && (_ && _ && _)) = true
  simp only [Bool.and_eq_true]
  refine ⟨hgoal, ⟨?_, hP.2⟩, hQ.2⟩
  change ((Tope.disj P Q).checkScope Ξ && (match Φ[i]? with
    | some φ => decide (φ = .disj P Q)
    | none => false)) = true
  simp [hsplit, hi]

/-- Replay every successful search in the original context at the original goal. -/
theorem search_verify {Ξ : CubeCtx} {Φ : TopeCtx} {i : Nat} {goal : Tope}
    {cert : TopeCert} (h : search Ξ Φ i goal = .ok cert) :
    verifyTopeCert Ξ Φ cert goal = true := by
  unfold search at h
  split at h
  · next a b c d r s hi =>
      dsimp only at h
      split at h
      · contradiction
      · next cP hP =>
          split at h
          · contradiction
          · next cQ hQ =>
              cases h
              exact verify_split hi (IntervalOrderSearch.search_verify hP)
                (IntervalOrderSearch.search_verify hQ)
  · contradiction
  · contradiction

/-- On well-sorted supported inputs, success is equivalent to reachability
in both interval-order graphs. -/
theorem search_ok_iff {Ξ : CubeCtx} {Φ : TopeCtx} {i : Nat} {a b c d r s : CubeTerm}
    (hi : Φ[i]? = some (.disj (.le a b) (.le c d)))
    (hΦ : Φ.all (Tope.checkScope Ξ) = true)
    (hgoal : (Tope.le r s).checkScope Ξ = true) :
    let left := Tope.le a b :: Φ
    let right := Tope.le c d :: Φ
    (∃ cert, search Ξ Φ i (.le r s) = .ok cert) ↔
      IntervalOrderSearch.Reachable left (IntervalOrderSearch.vertices left r s) r s ∧
      IntervalOrderSearch.Reachable right (IntervalOrderSearch.vertices right r s) r s := by
  have hsplit := List.all_eq_true.mp hΦ (.disj (.le a b) (.le c d)) (List.mem_of_getElem? hi)
  change ((Tope.le a b).checkScope Ξ && (Tope.le c d).checkScope Ξ) = true at hsplit
  simp only [Bool.and_eq_true] at hsplit
  constructor
  · rintro ⟨cert, h⟩
    simp only [search, hi] at h
    split at h
    · contradiction
    · next cP hP =>
        split at h
        · contradiction
        · next cQ hQ =>
            exact ⟨(IntervalOrderSearch.search_sound hP).1,
              (IntervalOrderSearch.search_sound hQ).1⟩
  · rintro ⟨hP, hQ⟩
    obtain ⟨cP, hcP⟩ := IntervalOrderSearch.search_complete
      (by simp [hsplit.1, hΦ]) hgoal hP
    obtain ⟨cQ, hcQ⟩ := IntervalOrderSearch.search_complete
      (by simp [hsplit.2, hΦ]) hgoal hQ
    exact ⟨.disjElim (.le a b) (.le c d) (.assume i) cP cQ, by simp [search, hi, hcP, hcQ]⟩

/-- Reindex the returned certificate along any typed cube substitution. -/
theorem search_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {Φ : TopeCtx} {i : Nat} {goal : Tope} {cert : TopeCert}
    (h : search Ξ Φ i goal = .ok cert) :
    verifyTopeCert Ξ' (TopeCtx.subst σ Φ) (cert.subst σ) (goal.subst σ) = true :=
  verifyTopeCert_subst σ (search_verify h)

/-- A resolved shape application with a supplied, untrusted typing tree. -/
structure Application where
  ctx : Context
  cube : Cube
  guard : Tope
  fiber : Expr
  fn : Expr
  point : CubeTerm
  splitIndex : Nat
  fnProof : FullVerify.Proof

namespace Application

/-- The fiber is instantiated at the written point, under the ambient context. -/
def judgment (a : Application) (sorted : checkCubeTyping a.ctx.cubes a.point a.cube = true) :
    Judgment :=
  .hasType a.ctx (.shapeApp a.fn a.point)
    (a.fiber.substCube (CubeSubst.single (checkCubeTyping_sound sorted)))

inductive Error where
  | pointSort
  | guard (reason : SearchError)
  | replay
  deriving DecidableEq, Repr

structure Checked (L : UniverseLimits) (a : Application) where
  sorted : checkCubeTyping a.ctx.cubes a.point a.cube = true
  proof : FullVerify.Proof
  accepted : (FullVerify.checker L).verify (a.judgment sorted) proof = true

/-- Search for the instantiated guard and replay the existing application
rule with the supplied function typing tree as its sole child. -/
def check (L : UniverseLimits) (a : Application) : Except Error (Checked L a) := do
  if sorted : checkCubeTyping a.ctx.cubes a.point a.cube = true then
    let σ := CubeSubst.single (checkCubeTyping_sound sorted)
    let cert ← (search a.ctx.cubes a.ctx.topes a.splitIndex (a.guard.subst σ)).mapError .guard
    let proof := FullVerify.Proof.node (.core (.shapeApp a.cube a.guard a.fiber a.fn a.point cert))
      [a.fnProof]
    if accepted : (FullVerify.checker L).verify (a.judgment sorted) proof = true then
      return ⟨sorted, proof, accepted⟩
    else
      throw .replay
  else
    throw .pointSort

theorem check_sound {L : UniverseLimits} {a : Application} {r : Checked L a}
    (_ : a.check L = .ok r) :
    (FullVerify.checker L).verify (a.judgment r.sorted) r.proof = true ∧
      Derivable L (a.judgment r.sorted) :=
  ⟨r.accepted, (FullVerify.checker L).sound r.accepted⟩

end Application
end RzkSource.Functions.ConditionalGuard
