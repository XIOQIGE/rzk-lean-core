import RzkSource.Check

/-!
# G0.1 correspondence for a single ordinary declaration

The independent judgment combines the byte grammar and resolution with a
syntax-directed formation inventory and two bounded kernel judgments.
The final theorem starts with the actual result of checking the input.
-/

namespace RzkSource
open RzkCore RzkCore.FullVerify

namespace Ordinary

/-- L0.1 chooses by structural equality, before evaluating the assignment. -/
def principal (l k : Level) : Level :=
  if l = k ∨ l = .succ k then l else if k = .succ l then k else .max l k

theorem principal_eval (ρ : Nat → Nat) (l k : Level) :
    (principal l k).eval ρ = (Level.max l k).eval ρ := by
  unfold principal
  split
  next h =>
    rcases h with rfl | rfl
    · simp [Level.eval]
    · simp [Level.eval, Nat.max_eq_left]
  split
  · subst k
    simp [Level.eval, Nat.max_eq_right]
  · rfl

/-- Newest annotation first. A variable decodes only from a universe,
which is unchanged by weakening. -/
inductive Forms (Γ : List Expr) : Expr → Level → Prop where
  | univ (l) : Forms Γ (.univ l) (.succ l)
  | var {n l} : Γ[n]? = some (.univ l) → Forms Γ (.var n) l

/-- Syntax-directed leaf typing with exact weakening or code formation.
Only a sum contributes additional inventory slots. -/
inductive Body (Γ : List Expr) : Expr → Expr → List Level → Prop where
  | var {n A T} : Γ[n]? = some A → T = A.renameTerm (· + (n + 1)) → Body Γ (.var n) T []
  | univ (l) : Body Γ (.univ l) (.univ (.succ l)) []
  | sigma {A B l k T} : Forms Γ A l → Forms (A :: Γ) B k →
      T = .univ (principal l k) → Body Γ (.sigma A B) T [l, k, .max l k, principal l k]

/-- Π and λ have independent written names but the same resolved domains.
The leaf parameter allows a different body rule for an importing client. -/
inductive Telescope (leaf : List Expr → Expr → Expr → List Level → Prop) :
    List Expr → Expr → Expr → Level → List Level → Prop where
  | result {Γ A t l ls} : Forms Γ A l → leaf Γ t A ls → Telescope leaf Γ A t l (l :: ls)
  | binder {Γ A B t l k ls} : Forms Γ A l → Telescope leaf (A :: Γ) B t k ls →
      Telescope leaf Γ (.pi A B) (.lam A t) (principal l k)
        (l :: .max l k :: principal l k :: ls)

theorem Forms.unique {Γ e l k} (a : Forms Γ e l) (b : Forms Γ e k) : l = k := by
  cases a with
  | univ => cases b; rfl
  | var ha =>
    cases b with
    | var hb => rw [ha] at hb; exact Expr.univ.inj (Option.some.inj hb)

theorem Body.unique {Γ t T xs ys} (a : Body Γ t T xs) (b : Body Γ t T ys) : xs = ys := by
  cases a with
  | univ | var => cases b; rfl
  | sigma ax ay _ =>
    cases b with
    | sigma bx by' _ => rw [ax.unique bx, ay.unique by']

/-- Even equal-valued expressions cannot replace the structural G0.1
classifier or any inventory slot at the same resolved claim. -/
theorem Telescope.unique {Γ A t l k xs ys} (a : Telescope Body Γ A t l xs)
    (b : Telescope Body Γ A t k ys) : l = k ∧ xs = ys := by
  induction a generalizing k ys with
  | result form term =>
    cases b with
    | result form' term' => rw [form.unique form', term.unique term']; exact ⟨rfl, rfl⟩
    | binder => cases form
  | binder form _ ih =>
    cases b with
    | result form' => cases form'
    | binder form' tail =>
      obtain ⟨rfl, rfl⟩ := ih tail
      rw [form.unique form']
      exact ⟨rfl, rfl⟩

/-- A closed G0.1 source judgment. No parsing or synthesis result, proof
tree, or verifier success occurs in its definition. The kernel judgments
enforce weakening, formation and typing against the actual declared type. -/
structure Typed (input : ByteArray) (v h : Nat) (d : Declaration) (c : Claim)
    (l : Level) (ls : List Level) : Prop where
  source : Source input d
  resolved : Resolves d c
  inventory : Telescope Body [] c.type c.body l ls
  height : v + 1 < h
  typeScope : (bounded v h (c.formation l)).Admissible [] (signature ls)
  bodyScope : (bounded v h c.typing).Admissible [] (signature ls)
  formation : Derivable (limits v h) (c.formation l)
  typing : Derivable (limits v h) c.typing

/-- Audit both channels on the actual tree, with no prior declarations. -/
def ClosedReplay (L : UniverseLimits) (j : Judgment) (p : Proof) : Prop :=
  ∃ r, replay L [] false j p = some r ∧ r.footprint = ⟨⟨[], []⟩, ⟨[], []⟩⟩

theorem closed_of_verify {L : UniverseLimits} {j p}
    (ok : (checker L).verify j p = true) : ClosedReplay L j p := by
  unfold checker at ok
  dsimp only at ok
  split at ok
  next _ eq => exact ⟨_, eq, rfl⟩
  next => contradiction

open Synthesis

private theorem join_eq (l k : Level) : joinLevel l k = principal l k := by
  by_cases h : l = k <;> simp [joinLevel, principal, h]

theorem bind_ok {α β ε : Type} {m : Except ε α} {f : α → Except ε β} {y : β}
    (ok : (m >>= f) = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error => contradiction
  | ok x => exact ⟨x, rfl, ok⟩

private theorem lookup_ok {s : Scope} {i pos a}
    (ok : variableProof s i pos = .ok a) : s.types[i]? = some a.1 := by
  unfold variableProof at ok
  split at ok
  next _ eq => cases ok; exact eq
  · contradiction

theorem atom_ok {s : Scope} {pos e a}
    (ok : formAtom s pos e = .ok a) : Forms s.types e a.level := by
  cases e <;> simp only [formAtom] at ok <;> try contradiction
  · obtain ⟨⟨t, p⟩, found, done⟩ := bind_ok ok
    cases t <;> try contradiction
    cases done
    exact .var (lookup_ok found)
  · cases ok
    exact .univ _

/-- Replay at the current binder depth. A project can supply earlier
declarations, while a standalone input starts with an empty list. -/
def Replays (L : UniverseLimits) (prior : List CheckedDeclaration)
    (Γ : Context) (t A : Expr) (p : Proof) : Prop :=
  (replay L prior false (.hasType Γ t A) p).isSome = true

private theorem lam_body {L prior Γ t A p q u B l k}
    (h : Replays L prior Γ (.lam A t) (.pi A B) (core (.lam A B t l k) [p, q, u])) :
    Replays L prior (Γ.withTerm A) t B u := by
  unfold Replays at *
  simp only [core, Proof.node, List.foldr, replay, Rule.references, Rule.planAt, Verify.compile,
    FullVerify.comparison, FullVerify.convert, Judgment.context, Bool.false_or, ↓reduceDIte,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some] at h
  apply Decidable.byContradiction
  intro bad
  have fail := Option.not_isSome_iff_eq_none.mp bad
  simp [premises, fail] at h

theorem goal_ok {L prior Γ t T r cs}
    (h : Replays L prior Γ t T (core r cs)) :
    ∃ a, Verify.compile L Γ r = some a ∧ a.goal = .hasType Γ t T := by
  unfold Replays at h
  simp only [core, Proof.node, replay, Rule.planAt, Judgment.context] at h
  cases he : Verify.compile L Γ r with
  | none => simp [he] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    by_cases e : a.goal = .hasType Γ t T
    · exact e
    · simp [he, e] at h

theorem body_ok {s pos e a L prior Γ T}
    (gen : bodyTerm s pos e = .ok a) (h : Replays L prior Γ e T a.proof) :
    Body s.types e T a.levels := by
  cases e <;> simp only [bodyTerm, termAtom] at gen
  · obtain ⟨_, step, done⟩ := bind_ok gen
    obtain ⟨_, found, endVar⟩ := bind_ok step
    unfold variableProof at found
    split at found
    next _ eq =>
      cases found
      cases endVar
      cases done
      obtain ⟨_, plan, goal⟩ := goal_ok h
      rw [Verify.compile] at plan
      split at plan <;> try contradiction
      cases plan
      cases goal
      exact .var eq rfl
    next => contradiction
  · cases gen
    obtain ⟨_, plan, goal⟩ := goal_ok h
    rw [Verify.compile] at plan
    cases plan
    cases goal
    exact .univ _
  all_goals obtain ⟨_, ha, step⟩ := bind_ok gen <;> try contradiction
  obtain ⟨_, hb, done⟩ := bind_ok step
  cases done
  obtain ⟨_, plan, goal⟩ := goal_ok h
  rw [Verify.compile] at plan
  cases plan
  cases goal
  simp only [join_eq]
  exact .sigma (atom_ok ha) (atom_ok hb) rfl

/-- The proof follows the executable recursion. The output classifier and
every inventory slot come from synthesis. At the leaf we also recover
the exact expected type from the successful replay of the generated tree. -/
theorem synthesis_at {leaf : Scope → Nat → Expr → Except Diagnostic TermEvidence}
    {rule : List Expr → Expr → Expr → List Level → Prop}
    {L prior Γ} (cubes : CubeCtx)
    (sound : ∀ {s pos e a Δ T}, leaf s pos e = .ok a →
      Replays L prior Δ e T a.proof → Δ.cubes = cubes → rule s.types e T a.levels)
    {s result body bs ty tm ev}
    (ok : synthesize leaf s result body bs ty tm = .ok ev)
    (typed : Replays L prior Γ tm ty ev.typing) (sameCubes : Γ.cubes = cubes) :
    Telescope rule s.types ty tm ev.formation.level ev.levels := by
  induction bs generalizing s ty tm ev Γ with
  | nil =>
    rw [synthesize] at ok
    obtain ⟨_, form, step⟩ := bind_ok ok
    obtain ⟨_, term, done⟩ := bind_ok step
    cases done
    exact .result (atom_ok form) (sound term typed sameCubes)
  | cons b bs ih =>
    rw [synthesize.eq_def] at ok
    split at ok <;> try contradiction
    rename_i _ _ _ eq
    cases eq
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok
    · obtain ⟨_, impossible, _⟩ := bind_ok ok
      cases impossible
    next h =>
      obtain rfl := Decidable.of_not_not h
      obtain ⟨_, form, step⟩ := bind_ok ok
      obtain ⟨_, tail, done⟩ := bind_ok step
      cases done
      simp only [join_eq]
      exact .binder (atom_ok form) (ih tail (lam_body typed) sameCubes)

theorem synthesis_ok {leaf : Scope → Nat → Expr → Except Diagnostic TermEvidence}
    {rule : List Expr → Expr → Expr → List Level → Prop}
    {L prior Γ}
    (sound : ∀ {s pos e a Δ T}, leaf s pos e = .ok a →
      Replays L prior Δ e T a.proof → rule s.types e T a.levels)
    {s result body bs ty tm ev}
    (ok : synthesize leaf s result body bs ty tm = .ok ev)
    (typed : Replays L prior Γ tm ty ev.typing) :
    Telescope rule s.types ty tm ev.formation.level ev.levels := by
  exact synthesis_at Γ.cubes (fun a b _ => sound a b) ok typed rfl

private theorem initial_annotation {level a A} (r : ResolvesAtom level [] a A) :
    A = .univ (.var 0) := by
  cases r with
  | var found => simp at found
  | sigma _ found _ => simp at found
  | univ => rfl

/-- The nonempty outer telescope starts in the empty ordinary context.
The first annotation must therefore be the written universe at slot zero. -/
theorem first_level {d : Declaration} {c : Claim} {leaf l ls}
    (res : Resolves d c) (inv : Telescope leaf [] c.type c.body l ls) :
    Level.succ (.var 0) ∈ ls := by
  have arity := res.typeArity
  have scope := res.type
  generalize d.type.binders = bs at scope arity
  generalize c.type = ty at scope inv
  generalize c.body = tm at inv
  cases scope with
  | result => contradiction
  | binder _ first _ =>
    cases initial_annotation first
    cases inv with
    | result form => cases form
    | binder form => cases form; exact List.mem_cons_self ..

theorem inventory_of_checkFile {input v h} {r : Checked input v h}
    (ok : checkFile input v h = .ok r) :
    Telescope Body [] r.claim.type r.claim.body r.level r.levels := by
  obtain ⟨_, body, _⟩ := closed_of_verify r.bodyOK
  have typed : Replays (limits v h) [] ⟨[], [], []⟩ r.claim.body r.claim.type r.bodyProof := by
    unfold Replays
    unfold Claim.typing at body
    rw [body]
    rfl
  unfold checkFile at ok
  split at ok
  · contradiction
  next =>
    obtain ⟨_, _, step⟩ := bind_ok ok
    obtain ⟨_, syn, step⟩ := bind_ok step
    obtain ⟨_, _, step⟩ := bind_ok step
    obtain ⟨_, _, step⟩ := bind_ok step
    obtain ⟨_, _, step⟩ := bind_ok step
    obtain ⟨_, _, done⟩ := bind_ok step
    cases done
    exact synthesis_ok body_ok syn typed

end Ordinary

/-- Every successful ordinary check yields the independent G0.1 judgment
on the full input and empty proof and conversion ledgers for both trees. -/
theorem checkFile_sound {input v h} {r : Checked input v h}
    (ok : checkFile input v h = .ok r) :
    Ordinary.Typed input v h r.decl r.claim r.level r.levels ∧
    Ordinary.ClosedReplay (limits v h) (r.claim.formation r.level) r.typeProof ∧
    Ordinary.ClosedReplay (limits v h) r.claim.typing r.bodyProof := by
  have inv := Ordinary.inventory_of_checkFile ok
  have mem := Ordinary.first_level r.resolved inv
  have height := r.typeScope.levels.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _ mem))
  obtain ⟨src, res, form, term⟩ := r.sound
  exact ⟨⟨src, res, inv, height, r.typeScope, r.bodyScope, form, term⟩,
    Ordinary.closed_of_verify r.typeOK, Ordinary.closed_of_verify r.bodyOK⟩

end RzkSource
