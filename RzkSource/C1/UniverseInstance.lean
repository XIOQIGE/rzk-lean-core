import RzkSource.C1.LevelReplay

/-!
# One supplied valuation of a resolved mRsk declaration

Hub #2180. The input is a resolved declaration and earlier environment,
not bytes or a proposed typing derivation. Checked applications are fresh
instances of complete exports. Within the alias fragment the entire chain
shares one expanded C1 judgment, proof forest and height. No result is
cached across a change of source, arguments, height or authorization.

A successful instance quantifies over no other valuations. The formation
and typing conclusions are syntactic and remain relative to the indicated
block of assumptions. Byte correspondence, general applications, uniform
schema verification and semantic height transfer are separate problems.
-/

namespace RzkSource.C1.Instance

open RzkCore RzkCore.C1 RzkCore.C1.Levels RzkCore.C1.Verify RzkCore.C1.Judgment

/-- Grant exactly the declaration, including its type and all instantiation
arguments. Two valuations of an unused slot are still different grants. -/
structure Requirement where
  declaration : Decl
  values : List Nat
  deriving DecidableEq, Repr

structure Input where
  earlier : List Decl
  current : Decl
  values : List Nat
  height : Nat
  grants : List Requirement
  deriving DecidableEq, Repr

/-- Only immutable input data and the resolved trace. There is no proof of
typing supplied by the producer or stored as an oracle in a cached result. -/
structure Result where
  input : Input
  chain : Chain
  recipe : Recipe
  deriving DecidableEq, Repr

def Result.requirements (r : Result) : List Requirement :=
  match r.recipe with
  | .assumeUnit | .assumeCode _ =>
    [⟨r.chain.leaf.source, r.chain.leaf.values (valuation r.input.values)⟩]
  | _ => []

def Result.authorized (r : Result) : Bool :=
  r.requirements.all (fun g => decide (g ∈ r.input.grants))

/-- Check structural maxima in the leaf's original telescope. Substitution
may cause slots to coincide, so reselecting J after substitution would
change the trace. Each alias simply passes through its callee's classifier. -/
def Frame.inventory (f : Frame) : List Level :=
  f.source.body.fields ++ f.source.body.joins.flatMap
    (fun j => [j.domain, j.fiber, j.raw, j.selected])

def Frame.presentation (f : Frame) (ρ : Nat → Nat) : Option Nat :=
  f.source.body.joins.getLast?.map (fun j => j.selected.eval (valuation (f.values ρ)))

def Frame.fits (f : Frame) (ρ : Nat → Nat) (height : Nat) : Bool :=
  checkUniverseBounds f.source.names.length (valuation (f.values ρ)) [] height f.inventory

/-- This interface consumes an already resolved snapshot. Require distinct
export identities, including the current one, before following an edge. -/
def validKeys (earlier : List Decl) (d : Decl) : Prop :=
  ((d :: earlier).map Decl.key).Nodup ∧ (d :: earlier).all (fun d => d.key.complete) = true

instance (earlier : List Decl) (d : Decl) : Decidable (validKeys earlier d) := by
  unfold validKeys
  infer_instance

/-- The named predicate contains the chain and arithmetic judgments,
the exact leaf interpretation, and a separate C1 typing judgment. -/
structure Accepted (earlier : List Decl) (d : Decl) (values : List Nat)
    (height : Nat) (grants : List Requirement) (r : Result) : Prop where
  input : r.input = ⟨earlier, d, values, height, grants⟩
  arity : values.length = d.names.length
  keys : validKeys earlier d
  path : Linked d.names.length (valuation values) earlier (root d) r.chain
  matchesBody : r.recipe.written = r.chain.leaf.body.map (Level.eval (valuation values))
  granted : ∀ g ∈ r.requirements, g ∈ grants
  classifier : ∀ l ∈ r.chain.leaf.presentation (valuation values), l = r.recipe.subject.level
  fieldsScoped : ∀ l ∈ r.chain.leaf.inventory, l.WellScoped r.chain.leaf.source.names.length
  levels : LevelsFit (valuation (r.chain.leaf.values (valuation values))) height
    r.chain.leaf.inventory
  heightOK : requiredHeight (Footprint.inspect r.recipe.forest) ≤ height
  replayed : (verifyTyping r.recipe.forest).isSome = true
  typing : CheckedTyping r.recipe.subject.context r.recipe.subject.term r.recipe.subject.type

private def requireFact (err : Failure) (p : Prop) [Decidable p] : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error err

private def certify (earlier : List Decl) (d : Decl) (values : List Nat)
    (height : Nat) (grants : List Requirement) :
    Except Failure { r : Result // Accepted earlier d values height grants r } := do
  let arity ← requireFact .arity (values.length = d.names.length)
  let keys ← requireFact .stale (validKeys earlier d)
  let ρ := valuation values
  let chain ← resolve d.names.length ρ earlier (root d)
  let chosen ← matchBody (chain.val.leaf.body.map (Level.eval ρ))
  let r : Result := ⟨⟨earlier, d, values, height, grants⟩, chain.val, chosen.val⟩
  let auth ← requireFact .authorization (r.authorized = true)
  let classifier ← requireFact .annotation
    ((chain.val.leaf.presentation ρ).all (fun l => decide (l = r.recipe.subject.level)) = true)
  let bounds ← requireFact .height (chain.val.leaf.fits ρ height = true)
  let fit ← requireFact .height (requiredHeight r.recipe.report ≤ height)
  let replay ← requireFact .replay (r.recipe.replay = true)
  have hi := (checkUniverseBounds_iff.mp bounds.down).2
  return ⟨r, rfl, arity.down, keys.down, chain.property, chosen.property,
    by simpa [Result.authorized, r] using auth.down,
    by simpa [Option.all_eq_true] using classifier.down,
    hi.1, hi.2, fit.down, replay.down, Recipe.replay_sound replay.down⟩

/-- Check the given valuation without searching for or filling any slot. -/
def check (earlier : List Decl) (d : Decl) (values : List Nat) (height : Nat)
    (grants : List Requirement) : Except Failure Result :=
  (certify earlier d values height grants).map Subtype.val

variable {earlier : List Decl} {d : Decl} {values : List Nat} {height : Nat}
  {grants : List Requirement} {r : Result}

theorem check_sound (ok : check earlier d values height grants = .ok r) :
    Accepted earlier d values height grants r := by
  unfold check at ok
  cases hcert : certify earlier d values height grants with
  | error _ =>
    rw [hcert] at ok
    contradiction
  | ok res =>
    rw [hcert] at ok
    have h : res.val = r := Except.ok.inj ok
    exact h ▸ res.property

/-- Project the concrete judgment directly from an executable recipe check. -/
theorem check_typing {recipe : Recipe}
    (ok : (check earlier d values height grants).toOption.map Result.recipe = some recipe) :
    CheckedTyping recipe.subject.context recipe.subject.term recipe.subject.type := by
  cases he : check earlier d values height grants with
  | error _ => simp [he, Except.toOption] at ok
  | ok out =>
    have h : out.recipe = recipe := by simpa [he, Except.toOption] using ok
    exact h ▸ (check_sound he).typing

theorem Accepted.constraints (h : Accepted earlier d values height grants r)
    (c : LevelConstraint) (hc : c ∈ d.bounds) : c.holds (valuation values) := by
  have sat := h.path.head.holds c hc
  rw [root_values h.arity] at sat
  exact sat

theorem Accepted.instances (h : Accepted earlier d values height grants r)
    (f : Frame) (hf : f ∈ r.chain.callers ++ [r.chain.leaf]) :
    (∀ c ∈ f.source.bounds, c.holds (valuation (f.values (valuation values)))) ∧
    (∀ l ∈ f.body.fields, l.WellScoped d.names.length) :=
  let admitted := h.path.all f hf
  ⟨admitted.holds, admitted.toScoped.fields_substituted⟩

theorem Accepted.specialization (h : Accepted earlier d values height grants r) :
    r.recipe.written = r.chain.leaf.source.body.map
      (Level.eval (valuation (r.chain.leaf.values (valuation values)))) :=
  h.matchesBody.trans (r.chain.leaf.eval_body _)

/-- The very same forest that yielded the typing judgment supplies both
strict level bounds. This statement is independent of the syntactic reserve. -/
theorem Accepted.footprint (h : Accepted earlier d values height grants r) :
    Fits (Footprint.inspect r.recipe.forest) height := fits_of_height h.heightOK

/-- Each selected join agrees with the raw maximum after substitution.
The original computation is bounded at the caller's actual height. -/
theorem Accepted.join (h : Accepted earlier d values height grants r)
    {j : Join} (hj : j ∈ r.chain.leaf.source.body.joins) :
    (j.selected.replace (images r.chain.leaf.args)).eval (valuation values) =
      (j.raw.replace (images r.chain.leaf.args)).eval (valuation values) ∧
    (j.raw.replace (images r.chain.leaf.args)).eval (valuation values) < height := by
  refine ⟨j.selected_eval _ _, ?_⟩
  rw [eval_apply]
  apply h.levels
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, hj, by simp⟩)

theorem Accepted.formation (h : Accepted earlier d values height grants r) :
    CheckedForm r.recipe.subject.context r.recipe.subject.type :=
  h.typing.formation

theorem Result.closed_iff (out : Result) :
    out.recipe.subject.terms = 0 ↔ out.requirements = [] := by
  cases out with
  | mk input chain recipe =>
    cases recipe <;> simp [Recipe.subject, requirements]
    case liftMap _ dir => cases dir <;> rfl
    all_goals rfl

/-- The authorized variable is the leaf at the actual vector. Neither an
alias nor an unused parameter can be erased to turn it into a closed term. -/
theorem Accepted.grant (h : Accepted earlier d values height grants r)
    (openBlock : r.recipe.subject.terms ≠ 0) :
    ⟨r.chain.leaf.source, r.chain.leaf.values (valuation values)⟩ ∈ grants := by
  apply h.granted
  have needed := mt r.closed_iff.mpr openBlock
  unfold Result.requirements at needed ⊢
  rw [h.input] at needed ⊢
  cases eq : r.recipe <;> simp [eq] at needed ⊢

/-- Compare the entire trace after fresh checking, including unused level
slots and transitive import sources, even if two resulting C1 types coincide. -/
def recheck (earlier : List Decl) (d : Decl) (values : List Nat) (height : Nat)
    (grants : List Requirement) (cached : Result) : Except Failure Unit :=
  match check earlier d values height grants with
  | .error e => .error e
  | .ok fresh => if fresh = cached then .ok () else .error .stale

theorem recheck_iff : recheck earlier d values height grants r = .ok () ↔
    check earlier d values height grants = .ok r := by
  unfold recheck
  cases check earlier d values height grants <;> simp

theorem recheck_sound (ok : recheck earlier d values height grants r = .ok ()) :
    Accepted earlier d values height grants r :=
  check_sound (recheck_iff.mp ok)

end RzkSource.C1.Instance
