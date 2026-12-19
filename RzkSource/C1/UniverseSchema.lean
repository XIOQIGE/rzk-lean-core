import RzkSource.C1.SymbolicLevel
import RzkSource.C1.UniverseInstance

/-!
# Uniform specialization of resolved C1 declarations

Hub #2184, Decl 0.1 §§3–4. Level variables live outside the C1 binders.
Specialization only evaluates the plan built by the symbolic check. The
witness certifies that the assumptions on levels are jointly satisfiable.
It is not used to infer an equation between symbolic levels.

The supported bodies have no extension or modal rules. One whole-export
alias expands to the same judgment as its callee. A hypothesis remains a
variable of the indicated block, with its actual declaration and vector
required as a grant. Semantic compatibility of different heights is separate.
-/

namespace RzkSource.C1.Instance.Schema

open RzkCore RzkCore.C1 RzkCore.C1.Levels RzkCore.C1.Judgment

/-- The proof-only insertion has a reflexivity witness. Entailment of
false from the top block would be a different, invalid certificate. -/
inductive Template where
  | identity (u : Level)
  | pack (u : Level)
  | liftMap (u : Level) (dir : Direction)
  | quoteU (u : Level)
  | star
  | viaDecode
  | viaInsert (u : Level)
  | assumeUnit
  | assumeCode (u : Level)
  deriving DecidableEq, Repr

def Template.eval (ρ : Nat → Nat) : Template → Recipe
  | .identity u => .identity (u.eval ρ)
  | .pack u => .pack (u.eval ρ)
  | .liftMap u d => .liftMap (u.eval ρ) d
  | .quoteU u => .quoteU (u.eval ρ)
  | .star => .star
  | .viaDecode => .viaDecode
  | .viaInsert u => .viaInsert (u.eval ρ) .reflexive
  | .assumeUnit => .assumeUnit
  | .assumeCode u => .assumeCode (u.eval ρ)

/-- A parameterized template takes its index from the first explicit
level in the substituted leaf. A constant template needs no level. -/
def Template.parameter : Template → Option Level
  | .identity u | .pack u | .liftMap u _ | .quoteU u | .viaInsert u | .assumeCode u => some u
  | .star | .viaDecode | .assumeUnit => none

/-- The complete public domain, with no condition on an imported telescope,
a new successful replay or a producer's model. -/
structure Valuation (d : Decl) (values : List Nat) : Prop where
  arity : values.length = d.names.length
  bounds : ∀ c ∈ d.bounds, c.holds (valuation values)

structure Plan where
  earlier : List Decl
  current : Decl
  chain : Chain
  template : Template
  deriving DecidableEq, Repr

def Plan.recipe (p : Plan) (values : List Nat) := p.template.eval (valuation values)

def Plan.frames (p : Plan) := p.chain.callers ++ [p.chain.leaf]

/-- Include original labels, structural joins, all transitive arguments
and the full derivation, including premises hidden by conversion. -/
def Plan.inventory (p : Plan) : List Level :=
  p.frames.flatMap (fun f => f.inventory.map (Level.replace (images f.args)))

def Plan.height (p : Plan) (values : List Nat) : Nat :=
  max (requiredUniverseHeight (valuation values) p.inventory)
    (requiredHeight (p.recipe values).report)

def Plan.instantiate (p : Plan) (values : List Nat) (height : Nat)
    (grants : List Requirement) : Result :=
  ⟨⟨p.earlier, p.current, values, height, grants⟩, p.chain, p.recipe values⟩

/-- Specialization preserves the checked judgment at exactly these levels.
A user asking for an authorized instance must actually supply the grants. -/
structure Specializes (earlier : List Decl) (d : Decl) (p : Plan) (values : List Nat) : Prop where
  path : Linked d.names.length (valuation values) earlier (root d) p.chain
  written : (p.recipe values).written = p.chain.leaf.source.body.map
    (Level.eval (valuation (p.chain.leaf.values (valuation values))))
  replay : (p.recipe values).replay = true
  typing : CheckedTyping (p.recipe values).subject.context (p.recipe values).subject.term
    (p.recipe values).subject.type
  footprint : Fits (Footprint.inspect (p.recipe values).forest) (p.height values)
  levels : ∀ f ∈ p.frames, LevelsFit (valuation (f.values (valuation values))) (p.height values)
    f.inventory
  instanceAt : ∀ h grants, p.height values ≤ h →
    (∀ g ∈ (p.instantiate values h grants).requirements, g ∈ grants) →
    Accepted earlier d values h grants (p.instantiate values h grants)

structure Uniform (earlier : List Decl) (d : Decl) (sample : List Nat) (p : Plan) : Prop where
  environment : p.earlier = earlier
  declaration : p.current = d
  inhabited : Valuation d sample
  parameter : ∀ u ∈ p.template.parameter,
    p.chain.leaf.body.fields.head? = some u ∧ u.WellScoped d.names.length
  specialize : ∀ values, Valuation d values → Specializes earlier d p values

private def same (bs : List LevelConstraint) (x y : Level) :
    Except Failure (PLift (∀ ρ, Satisfies bs ρ → x.eval ρ = y.eval ρ)) :=
  if ok : discharges bs (.eq x y) = true then
    .ok ⟨fun _ h => discharges_sound h ok⟩
  else .error .annotation

private structure Represents (bs : List LevelConstraint) (body : Body Level)
    (t : Template) : Prop where
  parameter : ∀ u ∈ t.parameter, body.fields.head? = some u
  written : ∀ ρ, Satisfies bs ρ → (t.eval ρ).written = body.map (Level.eval ρ)

/-- Check every label of the resolved leaf, including evidence erased by
its conclusion. The argument and result live under different object binders.
Level substitution commutes with these binders by Body.eval_replace. -/
private def compile (bs : List LevelConstraint) (body : Body Level) :
    Except Failure { t : Template // Represents bs body t } :=
  match body with
  | .identity (some u) a r .value => do
    let arg ← same bs u a
    let out ← same bs u r
    return ⟨.identity u, ⟨by simp [Template.parameter, Body.fields], by
      intro ρ h
      simp only [Template.eval, Recipe.written, Body.map, Option.map_some,
        ← arg.down ρ h, ← out.down ρ h]⟩⟩
  | .pack (some u) a (some v) b .value => do
    let arg ← same bs u a
    let code ← same bs u v
    let fiber ← same bs u b
    return ⟨.pack u, ⟨by simp [Template.parameter, Body.fields], by
      intro ρ h
      simp only [Template.eval, Recipe.written, Body.map, Option.map_some,
        ← arg.down ρ h, ← code.down ρ h, ← fiber.down ρ h]⟩⟩
  | .liftMap (some u) a l dir (some (step, k)) => do
    let arg ← same bs u a
    let lift ← same bs u l
    let label ← same bs u k
    if hd : step = dir then
      return ⟨.liftMap u dir, ⟨by simp [Template.parameter, Body.fields], by
        intro ρ h
        simp only [Template.eval, Recipe.written, Body.map, Option.map_some, Prod.map, id_eq, hd,
          ← arg.down ρ h, ← lift.down ρ h, ← label.down ρ h]⟩⟩
    else throw .annotation
  | .quoteU (some u) (some v) q => do
    let target ← same bs (.succ u) v
    let quote ← same bs (.succ u) q
    return ⟨.quoteU u, ⟨by simp [Template.parameter, Body.fields], by
      intro ρ h
      simp only [Template.eval, Recipe.written, Body.map, Option.map_some,
        ← target.down ρ h, ← quote.down ρ h, Level.eval]⟩⟩
  | .star => .ok ⟨.star, ⟨by simp [Template.parameter, Body.fields], fun _ _ => rfl⟩⟩
  | .viaDecode q e => do
    let quote ← same bs .zero q
    let el ← same bs .zero e
    return ⟨.viaDecode, ⟨by simp [Template.parameter, Body.fields], by
      intro ρ h
      simp only [Template.eval, Recipe.written, Body.map, ← quote.down ρ h, ← el.down ρ h,
        Level.eval]⟩⟩
  | .viaInsert (some u) q .reflexive => do
    let quote ← same bs (.succ u) q
    return ⟨.viaInsert u, ⟨by simp [Template.parameter, Body.fields], by
      intro ρ h
      simp only [Template.eval, Recipe.written, Body.map, Option.map_some, ← quote.down ρ h,
        Level.eval]⟩⟩
  | .assumeUnit => .ok ⟨.assumeUnit, ⟨by simp [Template.parameter, Body.fields], fun _ _ => rfl⟩⟩
  | .assumeCode (some u) =>
    .ok ⟨.assumeCode u, ⟨by simp [Template.parameter, Body.fields], fun _ _ => rfl⟩⟩
  | .identity none .. | .pack none .. | .pack _ _ none .. | .liftMap none ..
  | .quoteU none .. | .quoteU _ none _ | .viaInsert none .. | .assumeCode none => .error .bare
  | .identity _ _ _ .code | .pack _ _ _ _ .code => .error .binder
  | .liftMap _ _ _ _ none => .error .missingMap
  | .viaInsert _ _ .falseGuard => .error .replay
  | .use _ => .error .stale

/-- Reduction of the actual verifier, with the universe parameter still
arbitrary. This uses the exact #2180 forest, not a new typing rule. -/
theorem Template.replay (t : Template) (ρ : Nat → Nat) : (t.eval ρ).replay = true := by
  cases t with
  | liftMap _ dir => cases dir <;> rfl
  | _ => rfl

/-- Compute the classifier of a template after evaluation, with C1 maxima. -/
private def classifier : Body Nat → Option Nat
  | .identity (some u) a b _ => some (max (u+1) (max a b))
  | .pack (some u) a (some v) b _ => some (max (u+1) (max a (max (v+1) b)))
  | .liftMap (some u) a l .up _ => some (max (u+1) (max a (l+1)))
  | .liftMap (some u) a l .down _ => some (max (u+1) (max (l+1) a))
  | _ => none

/-- Form J in the original telescope, before any level substitution.
Only its value is compared with the C1 classifier. -/
private theorem present_eval (b : Body Level) (ρ : Nat → Nat) :
    b.joins.getLast?.map (fun j => j.selected.eval ρ) = classifier (b.map (Level.eval ρ)) := by
  cases b <;> try rfl
  case' identity u _ _ _ => cases u
  case' pack u _ v _ _ => cases u <;> cases v
  case' liftMap u _ _ dir _ => cases u <;> cases dir
  all_goals simp [Body.joins, Body.map, classifier, Join.selected, Ordinary.principal_eval, Level.eval]

private theorem classifier_eq (r : Recipe) (l : Nat) (mem : l ∈ classifier r.written) :
    l = r.subject.level := by
  cases r
  case' liftMap _ dir => cases dir
  all_goals simp only [Recipe.written, classifier, Option.mem_def] at mem
  all_goals try contradiction
  all_goals cases mem; rfl

private theorem presentation_eq {r : Recipe} {f : Frame} {ρ : Nat → Nat}
    (exactBody : r.written = f.source.body.map (Level.eval (valuation (f.values ρ)))) :
    ∀ l ∈ f.presentation ρ, l = r.subject.level := by
  unfold Frame.presentation
  rw [present_eval, ← exactBody]
  exact classifier_eq r

/-- A successful structural resolution at the witness supplies the scopes
and fixes the chain. Only the arithmetic content varies. -/
private theorem transport {n : Nat} {w ρ : Nat → Nat} {earlier : List Decl} {f : Frame}
    {chain : Chain} (path : Linked n w earlier f chain)
    (bounds : ∀ g ∈ chain.callers ++ [chain.leaf], Satisfies g.bounds ρ) :
    Linked n ρ earlier f chain := by
  have move {g : Frame} (old : Admissible n w g) (sat : Satisfies g.bounds ρ) :
      Admissible n ρ g :=
    ⟨old.toScoped, fun c hc => ⟨(old.boundsHold c hc).1, sat c hc⟩⟩
  induction path with
  | terminal ha terminal =>
    exact .terminal (move ha (bounds _ (by simp))) terminal
  | use ha edge pos key profile _ ih =>
    exact .use (move ha (bounds _ (by simp))) edge pos key profile
      (ih (fun g hg => bounds g (List.mem_cons_of_mem _ hg)))

private theorem caller_bounds {d : Decl} {values : List Nat} (ok : Valuation d values) :
    Satisfies (root d).bounds (valuation values) := by
  intro c hc
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hc
  apply (holds_apply _ _ original).mpr
  change original.holds (valuation ((root d).values (valuation values)))
  rw [root_values ok.arity]
  exact ok.bounds original ho

/-- Evaluate each frame's original inventory at its actual argument vector.
The height is sufficient, and may count unused arguments conservatively. -/
theorem Plan.levels (p : Plan) (values : List Nat) (f : Frame) (hf : f ∈ p.frames) :
    LevelsFit (valuation (f.values (valuation values))) (p.height values) f.inventory := by
  intro l hl
  unfold Frame.values
  rw [← eval_apply]
  have mem : l.replace (images f.args) ∈ p.inventory :=
    List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem hl⟩
  exact (levelsFit_requiredUniverseHeight _ _).mono (Nat.le_max_left _ _) _ mem

theorem Plan.footprint (p : Plan) (values : List Nat) :
    Fits (Footprint.inspect (p.recipe values).forest) (p.height values) :=
  fits_of_height (Nat.le_max_right _ _)

private def covers (bs : List LevelConstraint) (frames : List Frame) : Bool :=
  frames.all (fun f => f.bounds.all (discharges bs))

private def inventoriesScoped (frames : List Frame) : Bool :=
  frames.all (fun f => f.inventory.all (Level.checkScope f.source.names.length))

private theorem covers_sound {frames : List Frame} {bs : List LevelConstraint} {ρ : Nat → Nat}
    (ok : covers bs frames = true) (sat : Satisfies bs ρ) :
    ∀ f ∈ frames, Satisfies f.bounds ρ := by
  intro f hf c hc
  exact discharges_sound sat (List.all_eq_true.mp (List.all_eq_true.mp ok f hf) c hc)

private theorem uniform_of_plan (p : Plan) {sample : List Nat}
    (arity : sample.length = p.current.names.length)
    (keys : validKeys p.earlier p.current)
    (path : Linked p.current.names.length (valuation sample) p.earlier (root p.current) p.chain)
    (covered : covers (root p.current).bounds p.frames = true)
    (scopeOK : inventoriesScoped p.frames = true)
    (body : Represents (root p.current).bounds p.chain.leaf.body p.template) :
    Uniform p.earlier p.current sample p := by
  have leaf : p.chain.leaf ∈ p.frames := List.mem_append_right _ (by simp)
  have fields : ∀ l ∈ p.chain.leaf.inventory, l.WellScoped p.chain.leaf.source.names.length :=
    fun l hl => Level.checkScope_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp scopeOK _ leaf) l hl)
  refine ⟨rfl, rfl, ⟨arity, ?_⟩, ?_, ?_⟩
  · intro c hc
    have sat := path.head.holds c hc
    rw [root_values arity] at sat
    exact sat
  · intro u hu
    have first := body.parameter u hu
    exact ⟨first, (path.all _ leaf).toScoped.fields_substituted u
      (List.mem_of_mem_head? first)⟩
  · intro values ok
    have sat := caller_bounds ok
    have linked := transport path (covers_sound covered sat)
    have matchesBody : (p.recipe values).written = p.chain.leaf.body.map (Level.eval (valuation values)) :=
      body.written _ sat
    have written := matchesBody.trans (p.chain.leaf.eval_body _)
    have replay : (p.recipe values).replay = true := p.template.replay _
    have typed := Recipe.replay_sound replay
    exact ⟨linked, written, replay, typed, p.footprint values, p.levels values, fun _ _ hh granted =>
      ⟨rfl, ok.arity, keys, linked, matchesBody, granted, presentation_eq written, fields,
        (p.levels values _ leaf).mono hh, Nat.le_trans (Nat.le_max_right _ _) hh, replay, typed⟩⟩

private def certify (earlier : List Decl) (d : Decl) (sample : List Nat) :
    Except Failure {p : Plan // Uniform earlier d sample p} := do
  if arity : sample.length = d.names.length then
    if keys : validKeys earlier d then
      let path ← resolve d.names.length (valuation sample) earlier (root d)
      let bs := (root d).bounds
      let frames := path.val.callers ++ [path.val.leaf]
      if covered : covers bs frames = true then
        if scopeOK : inventoriesScoped frames = true then
          let body ← compile bs path.val.leaf.body
          let p : Plan := ⟨earlier, d, path.val, body.val⟩
          return ⟨p, uniform_of_plan p arity keys path.property covered scopeOK body.property⟩
        else throw .scope
      else throw .bound
    else throw .stale
  else throw .arity

/-- Check one resolved schema. The supplied satisfying assignment is only
used to witness nonemptiness and resolve the ordered call path. Check every
callee constraint and every template equation symbolically in the caller. -/
def check (earlier : List Decl) (d : Decl) (sample : List Nat) : Except Failure Plan :=
  (certify earlier d sample).map Subtype.val

variable {earlier : List Decl} {d : Decl} {sample : List Nat} {p : Plan}

/-- No rechecking premise and no quantification over a universe tower. -/
theorem check_sound (ok : check earlier d sample = .ok p) : Uniform earlier d sample p := by
  unfold check at ok
  cases cert : certify earlier d sample with
  | error _ =>
    rw [cert] at ok
    contradiction
  | ok out =>
    rw [cert] at ok
    have h : out.val = p := Except.ok.inj ok
    exact h ▸ out.property

theorem check_typing (ok : check earlier d sample = .ok p)
    (values : List Nat) (h : Valuation d values) :
    CheckedTyping (p.recipe values).subject.context (p.recipe values).subject.term
      (p.recipe values).subject.type :=
  ((check_sound ok).specialize values h).typing

end RzkSource.C1.Instance.Schema
