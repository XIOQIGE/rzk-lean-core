import RzkCore.C1.Levels
import RzkSource.Correspondence

/-!
# Explicit level plans for a resolved mRsk declaration

Hub #2180, L0.1 (#1101) and Decl 0.1 §3 (#2178). The input sits after
name resolution. A use denotes a whole earlier export applied to an ordered
level vector. Its meaning here is fresh expansion, with no term applications
or opaque unfolding. Each edge strictly shortens the earlier environment.
The chain retains the original declarations and their substitutions into
the initial caller, even when the supplied valuation identifies two slots.

Only the arithmetic interface of UniverseBounds and the structural choice
Ordinary.principal are reused from the earlier profile. The judgments and
proof forests of this profile are C1.
-/

namespace RzkSource.C1.Instance

open RzkCore RzkCore.C1.Levels

/-- Qualified name includes the section origin. Keeping the profile and
options here prevents a use from silently selecting another reading. -/
structure Key where
  repository : String
  revision : String
  path : String
  name : String
  profile : String
  options : List String := []
  deriving DecidableEq, Repr

/-- Presence of the resolved identity fields. Establishing that these describe
a particular source file belongs to the upstream resolution relation. -/
def Key.complete (k : Key) : Bool :=
  [k.repository, k.revision, k.path, k.name, k.profile].all (fun s => !s.isEmpty)

inductive Slot where
  | code | value
  deriving DecidableEq, Repr

inductive Direction where
  | up | down
  deriving DecidableEq, Repr

/-- Alternative equality premises for the proof-only insertion. A false
guard must still pass the verifier in the actual ambient block. -/
inductive Reason where
  | reflexive | falseGuard
  deriving DecidableEq, Repr

structure Call (α : Type) where
  earlier : Nat
  key : Key
  args : List α
  deriving DecidableEq, Repr

/-- The two bound variables of a function are A and x, in that order.
A missing written U level is retained as none. The El, quote and map labels
are supplied evidence and must be checked. The two Unit conversions have
the same final subject as star, with different proof-only fields. -/
inductive Body (α : Type) where
  | identity (code : Option α) (arg result : α) (body : Slot)
  | pack (code : Option α) (arg : α) (first : Option α) (fiber : α) (second : Slot)
  | liftMap (code : Option α) (decoded lift : α) (type : Direction)
      (step : Option (Direction × α))
  | quoteU (source target : Option α) (quote : α)
  | star
  | viaDecode (quote el : α)
  | viaInsert (source : Option α) (quote : α) (reason : Reason)
  | assumeUnit
  | assumeCode (code : Option α)
  | use (call : Call α)
  deriving DecidableEq, Repr

def Body.map (f : α → β) : Body α → Body β
  | .identity u a b x => .identity (u.map f) (f a) (f b) x
  | .pack u a v b x => .pack (u.map f) (f a) (v.map f) (f b) x
  | .liftMap u a l t step => .liftMap (u.map f) (f a) (f l) t (step.map (Prod.map id f))
  | .quoteU u v q => .quoteU (u.map f) (v.map f) (f q)
  | .star => .star
  | .viaDecode q e => .viaDecode (f q) (f e)
  | .viaInsert u q r => .viaInsert (u.map f) (f q) r
  | .assumeUnit => .assumeUnit
  | .assumeCode u => .assumeCode (u.map f)
  | .use c => .use ⟨c.earlier, c.key, c.args.map f⟩

def Body.fields : Body α → List α
  | .identity u a b _ => u.toList ++ [a, b]
  | .pack u a v b _ => u.toList ++ [a] ++ v.toList ++ [b]
  | .liftMap u a l _ step => u.toList ++ [a, l] ++ (step.map Prod.snd).toList
  | .quoteU u v q => u.toList ++ v.toList ++ [q]
  | .star | .assumeUnit => []
  | .viaDecode q e => [q, e]
  | .viaInsert u q _ => u.toList ++ [q]
  | .assumeCode u => u.toList
  | .use c => c.args

theorem Body.fields_map (b : Body α) (f : α → β) :
    (b.map f).fields = b.fields.map f := by
  cases b <;> simp [map, fields, Option.toList_map, Function.comp_def]

theorem Body.map_map (b : Body α) (f : α → β) (g : β → γ) :
    (b.map f).map g = b.map (fun x => g (f x)) := by
  cases b <;> simp [map, Function.comp_def, Prod.map]
  rfl

/-- The same simultaneous substitution acts under the two object binders,
in the evidence for conversions and on every argument of an imported call. -/
theorem Body.eval_replace (b : Body Level) (ρ : Nat → Nat) (σ : Nat → Level) :
    (b.map (Level.replace σ)).map (Level.eval ρ) =
      b.map (Level.eval (fun i => (σ i).eval ρ)) := by
  rw [map_map]
  exact congrArg (fun f => b.map f) (funext (Level.eval_replace ρ σ))

theorem Body.replace_comp (b : Body Level) (σ τ : Nat → Level) :
    (b.map (Level.replace σ)).map (Level.replace τ) =
      b.map (Level.replace (fun i => (σ i).replace τ)) := by
  rw [map_map]
  exact congrArg (fun f => b.map f) (funext (Level.replace_comp σ τ))

/-- Both the principal maximum and the structural L0.1 presentation are
recoverable from the two original inputs, before substitution. -/
structure Join where
  domain : Level
  fiber : Level
  deriving DecidableEq, Repr

def Join.raw (j : Join) := Level.max j.domain j.fiber
def Join.selected (j : Join) := Ordinary.principal j.domain j.fiber

theorem Join.selected_eval (j : Join) (σ : Nat → Level) (ρ : Nat → Nat) :
    (j.selected.replace σ).eval ρ = (j.raw.replace σ).eval ρ := by
  rw [Level.eval_replace, Level.eval_replace]
  exact Ordinary.principal_eval _ _ _

/-- Inner-to-outer order. Alias frames have no new binding operations. -/
def Body.joins : Body Level → List Join
  | .identity (some u) a b _ =>
    let inner : Join := ⟨a, b⟩
    [inner, ⟨.succ u, inner.selected⟩]
  | .pack (some u) a (some v) b _ =>
    let pair : Join := ⟨.succ v, b⟩
    let inner : Join := ⟨a, pair.selected⟩
    [pair, inner, ⟨.succ u, inner.selected⟩]
  | .liftMap (some u) a l dir _ =>
    let inner : Join := match dir with
      | .up => ⟨a, .succ l⟩
      | .down => ⟨.succ l, a⟩
    [inner, ⟨.succ u, inner.selected⟩]
  | _ => []

def Body.edge : Body α → Option (Call α)
  | .use c => some c
  | _ => none

theorem Body.of_edge {b : Body α} {c : Call α} (h : b.edge = some c) : b = .use c := by
  cases b <;> simp_all [edge]

structure Decl where
  key : Key
  names : List String
  bounds : List LevelConstraint
  body : Body Level
  deriving DecidableEq, Repr

/-- A declaration and its level vector in the initial caller's scope. -/
structure Frame where
  source : Decl
  args : List Level
  deriving DecidableEq, Repr

def Frame.body (f : Frame) : Body Level := f.source.body.map (Level.replace (images f.args))
def Frame.bounds (f : Frame) := f.source.bounds.map (LevelConstraint.replace (images f.args))
def Frame.values (f : Frame) (ρ : Nat → Nat) := f.args.map (Level.eval ρ)

theorem Frame.eval_body (f : Frame) (ρ : Nat → Nat) :
    f.body.map (Level.eval ρ) = f.source.body.map (Level.eval (valuation (f.values ρ))) := by
  unfold body
  rw [Body.eval_replace]
  rw [show (fun i => (images f.args i).eval ρ) = valuation (f.values ρ) from
    funext (eval_images ρ f.args)]

/-- At each edge, evaluating the substituted arguments in the initial caller
returns precisely the vector computed in this frame's own telescope. -/
theorem Frame.eval_call {f : Frame} {c : Call Level} (ρ : Nat → Nat) (h : f.body.edge = some c) :
    f.source.body.map (Level.eval (valuation (f.values ρ))) =
      .use ⟨c.earlier, c.key, c.args.map (Level.eval ρ)⟩ := by
  rw [← f.eval_body, Body.of_edge h]
  rfl

def root (d : Decl) : Frame := ⟨d, (List.range d.names.length).map Level.var⟩

theorem root_values {d : Decl} {values : List Nat} (h : values.length = d.names.length) :
    (root d).values (valuation values) = values := by
  apply List.ext_getElem
  · simp [root, Frame.values, h]
  · intro i _ hi
    simp [root, Frame.values, Level.eval, valuation, hi]

/-- No source slot may be resolved via the default case of images.
Scope is tested on the unmodified declaration, including unused binders. -/
structure Scoped (n : Nat) (f : Frame) : Prop where
  distinct : f.source.names.Nodup
  named : ∀ name ∈ f.source.names, name ≠ ""
  arity : f.args.length = f.source.names.length
  args : ∀ l ∈ f.args, l.WellScoped n
  fields : ∀ l ∈ f.source.body.fields, l.WellScoped f.source.names.length
  bounds : ∀ c ∈ f.source.bounds, c.WellScoped f.source.names.length

def Frame.checkScope (f : Frame) (n : Nat) : Bool :=
  decide f.source.names.Nodup &&
  f.source.names.all (fun name => decide (name ≠ "")) &&
  decide (f.args.length = f.source.names.length) &&
  f.args.all (Level.checkScope n) &&
  f.source.body.fields.all (Level.checkScope f.source.names.length) &&
  f.source.bounds.all (LevelConstraint.checkScope f.source.names.length)

theorem Frame.checkScope_iff {f : Frame} {n : Nat} :
    f.checkScope n = true ↔ Scoped n f := by
  simp only [checkScope, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Level.checkScope_iff, LevelConstraint.checkScope_iff]
  exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩ => ⟨a, b, c, d, e, g⟩,
    fun h => ⟨⟨⟨⟨⟨h.distinct, h.named⟩, h.arity⟩, h.args⟩, h.fields⟩, h.bounds⟩⟩

theorem Scoped.fields_substituted {n : Nat} {f : Frame} (h : Scoped n f) :
    ∀ l ∈ f.body.fields, l.WellScoped n := by
  rw [Frame.body, Body.fields_map]
  intro l hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  apply (h.fields x hx).replace
  intro i hi
  have hlt : i < f.args.length := h.arity.symm ▸ hi
  simpa [images, hlt] using h.args _ (List.getElem_mem (l := f.args) hlt)

/-- Bound arithmetic alone introduces no universe object. Written judgment
and premise levels have a separate check on the replayed forest. -/
def Frame.checkBounds (f : Frame) (n : Nat) (ρ : Nat → Nat) : Bool :=
  checkUniverseBounds n ρ f.bounds 0 []

structure Admissible (n : Nat) (ρ : Nat → Nat) (f : Frame) : Prop extends Scoped n f where
  boundsHold : ∀ c ∈ f.bounds, c.WellScoped n ∧ c.holds ρ

theorem Frame.admissible {f : Frame} {n : Nat} {ρ : Nat → Nat}
    (scope : f.checkScope n = true) (checked : f.checkBounds n ρ = true) : Admissible n ρ f :=
  ⟨checkScope_iff.mp scope, (checkUniverseBounds_iff.mp checked).1⟩

/-- Satisfaction in the callee's own telescope at the exact argument vector. -/
theorem Admissible.holds {f : Frame} {n : Nat} {ρ : Nat → Nat} (h : Admissible n ρ f)
    (c : LevelConstraint) (hc : c ∈ f.source.bounds) :
    c.holds (valuation (f.values ρ)) :=
  (holds_apply ρ f.args c).mp (h.boundsHold _ (List.mem_map_of_mem hc)).2

inductive Failure where
  | arity | scope | bound | stale | bare | annotation | binder | missingMap
  | authorization | height | replay
  deriving DecidableEq, Repr

structure Chain where
  callers : List Frame
  leaf : Frame
  deriving DecidableEq, Repr

/-- Each use points into the strict earlier environment of its owner.
The argument vector has already been substituted into the root scope.
Every declaration in the chain is checked at the same caller valuation. -/
inductive Linked (n : Nat) (ρ : Nat → Nat) : List Decl → Frame → Chain → Prop where
  | terminal {env f} : Admissible n ρ f → f.body.edge = none →
      Linked n ρ env f ⟨[], f⟩
  | use {env f c d older chain} : Admissible n ρ f → f.body.edge = some c →
      env.drop c.earlier = d :: older → d.key = c.key →
      d.key.profile = f.source.key.profile → Linked n ρ older ⟨d, c.args⟩ chain →
      Linked n ρ env f ⟨f :: chain.callers, chain.leaf⟩

theorem Linked.head {n ρ env f chain} (h : Linked n ρ env f chain) : Admissible n ρ f := by
  cases h <;> assumption

theorem Linked.all {n ρ env f chain} (h : Linked n ρ env f chain) :
    ∀ g ∈ chain.callers ++ [chain.leaf], Admissible n ρ g := by
  induction h with
  | terminal ha _ => simpa using ha
  | use ha _ _ _ _ _ ih => simpa using And.intro ha ih

/-- Look up only earlier exports. The index fixes the occurrence and the
full key guards against reordering or changing the selected revision.
Every edge also requires a common declaration profile (Decl 0.1). -/
def resolve (n : Nat) (ρ : Nat → Nat) (env : List Decl) (f : Frame) :
    Except Failure { chain : Chain // Linked n ρ env f chain } :=
  if f.args.length ≠ f.source.names.length then .error .arity
  else if hs : f.checkScope n = true then
    if hb : f.checkBounds n ρ = true then
      let a := Frame.admissible hs hb
      match he : f.body.edge with
      | none => .ok ⟨⟨[], f⟩, .terminal a he⟩
      | some c =>
        match hd : env.drop c.earlier with
        | [] => .error .stale
        | d :: older =>
          if hk : d.key = c.key ∧ d.key.profile = f.source.key.profile then
            match resolve n ρ older ⟨d, c.args⟩ with
            | .error err => .error err
            | .ok child =>
              .ok ⟨⟨f :: child.val.callers, child.val.leaf⟩, .use a he hd hk.1 hk.2 child.property⟩
          else .error .stale
    else .error .bound
  else .error .scope
termination_by env.length
decreasing_by
  have le := congrArg List.length hd
  simp only [List.length_drop, List.length_cons] at le
  omega

end RzkSource.C1.Instance
