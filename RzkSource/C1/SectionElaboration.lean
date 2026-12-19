import RzkSource.C1.SectionReader
import RzkSource.C1.SectionReplay

/-!
# Check and recheck the first explicit section

The reader and resolver propose a source and action. The independent relation
requires exact spelling, accessible names, justified insertions and fresh
instances of the resolved dependencies. The checker also replays the
C1 proof of the generalized definition in the supplied prefix.
-/

namespace RzkSource.C1.Section

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify RzkCore.C1.Levels

def Evidence.goals (e : Evidence) := e.target.goals e.input.context.params.level

def Evidence.forest (e : Evidence) : Forest e.goals :=
  e.action.forest e.input.context.params.level e.input.context.params.projection

structure Checked (i : Input) (out : Evidence) : Prop where
  elaborates : Elaborates i out
  suppliedParameter : CheckedTyping (ambient i.context.params.level)
    i.context.params.projection.term (decoded i.context.params.level 2)
  proof : out.forest.replay.isSome = true
  footprint : Fits (Footprint.inspect out.forest) i.context.height
  typing : CheckedTyping (ambient i.context.params.level) out.target.term out.target.type
  formation : CheckedForm (ambient i.context.params.level) out.target.type

instance (p : Prefix) (l : Locals) : Decidable (l.validFor p) := by
  cases l <;> unfold Locals.validFor <;> infer_instance

instance (p : Prefix) (s : Source) : Decidable (expectedCode p s) := by
  unfold expectedCode
  infer_instance

instance (s : Source) (n : Nat) (v : String) (arg : Argument → Prop) [DecidablePred arg] :
    Decidable (Calls s n v arg) := by
  unfold Calls
  split <;> infer_instance

instance (p : Prefix) (s : Source) (a : Action) : Decidable (Means p s a) := by
  cases a <;> unfold Means
  case line => cases s.locals <;> infer_instance
  all_goals infer_instance

instance (e : Context) (s : Source) : Decidable (Names e s) := by
  unfold Names
  infer_instance

private def ensure (s : Source) (stage : Stage) (site : Site) (p : Prop) [Decidable p] :
    Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error ⟨stage, s.span site⟩

private def diagnostic (s : Source) (site : Site) : Instance.Failure → Failure
  | .authorization => ⟨.authorization, s.span site⟩
  | .height => ⟨.height, s.span site⟩
  | .arity | .scope | .bound => ⟨.level, s.span site⟩
  | .replay => ⟨.invalid, s.span site⟩
  | _ => ⟨.dependency, s.span site⟩

private def given (e : Context) (s : Source) :
    Except Failure {out : Option Instance.Result // Supplied e out} :=
  match h : e.params.origin with
  | none => .ok ⟨none, by simp [Supplied, h]⟩
  | some d => do
    let k ← ensure s .dependency .sectionName
      (d.key.profile = e.current.profile ∧ d.key.name = e.params.code ∧ d.key.options = ["assume"])
    let consistent ← ensure s .dependency .sectionName (Agrees e d)
    match ok : Instance.check [] d [e.params.level] e.height e.grants with
    | .error err => throw (diagnostic s .sectionName err)
    | .ok out =>
      let exactCode ← ensure s .dependency .sectionName (out.recipe = .assumeCode e.params.level)
      return ⟨some out, by
        unfold Supplied
        rw [h]
        exact ⟨k.down.1, k.down.2.1, k.down.2.2, Instance.check_sound ok,
          exactCode.down, consistent.down⟩⟩

private def resolveCall (e : Context) (s : Source) :
    Except Failure {link : Option Link // Imported e s link} :=
  match call : s.invocation with
  | none => .ok ⟨none, by simp [Imported, call]⟩
  | some c => do
    let idx := e.earlier.findIdx (·.looksUp c.qualified)
    match path : (e.earlier.map Entry.source).drop idx with
    | [] => throw ⟨.dependency, s.span .operator⟩
    | d :: prior =>
      let key ← ensure s .dependency .operator
        (legal c.library = true ∧ legal c.symbol = true ∧
          (e.earlier.map Entry.binding)[idx]? = some (some c.qualified) ∧
          d.key.profile = e.current.profile)
      let license ← ensure s .argument .supplied (d.key.options = optionsFor c.typeArg)
      match ok : Instance.check prior d [c.level] e.height [] with
      | .error err => throw (diagnostic s .level err)
      | .ok result =>
        let actual ← ensure s .dependency .operator (result.recipe = .identity c.level)
        let visible ← ensure s .dependency .operator
          ((fileOf e.current :: fileRoute result).Nodup ∧
            ∀ f ∈ result.chain.callers ++ [result.chain.leaf], transparent f.source.key = true)
        have accepted := Instance.check_sound ok
        return ⟨some ⟨idx, result⟩, by
          unfold Imported
          rw [call]
          simp only [accepted.input]
          exact ⟨key.down.1, key.down.2.1, path, key.down.2.2.1, key.down.2.2.2,
            license.down, accepted, actual.down, visible.down⟩⟩

private def findRef (p : Prefix) (s : Source) (value : String) : Except Failure Ref :=
  match [Ref.first, .second, .parameter, .x, .y].find? (fun r => r.name p s.locals == value) with
  | some r => .ok r
  | none => .error ⟨.scope, s.span .argument⟩

/-- Classify failures at the written slot. The independent Means check
below also validates the resolver's proposed role and annotations. -/
private def infer (p : Prefix) (s : Source) : Except Failure Action := do
  match s.locals with
  | .shape i =>
    match s.body with
    | .line j =>
      if i != j then throw ⟨.scope, s.span .argument⟩
      return .line
    | _ => throw ⟨.scope, s.span .argument⟩
  | .objects _ a _ b =>
    if ¬ Decodes p a then throw ⟨.expected, s.span .typeX⟩
    if ¬ Decodes p b then throw ⟨.expected, s.span .typeY⟩
    match s.body with
    | .variable x =>
      if let .lift .. := s.expected then throw ⟨.coercion, s.span .argument⟩
      return .keep (← findRef p s x)
    | .up n x =>
      if n != p.level then throw ⟨.coercion, s.span .operator⟩
      return .raise (← findRef p s x)
    | .star => return .star
    | .line _ => throw ⟨.scope, s.span .argument⟩
    | .call c =>
      if c.value = "⋆" then
        if c.level != 0 then throw ⟨.level, s.span .level⟩
        if c.typeArg = .omitted then throw ⟨.ambiguous, s.span .supplied⟩
        if c.typeArg != .unitCode && c.typeArg != .positionalUnit then
          throw ⟨.argument, s.span .supplied⟩
        return .applyUnit
      if c.level != p.level then throw ⟨.level, s.span .level⟩
      if c.typeArg != .omitted && c.typeArg != .named p.code && c.typeArg != .positional p.code then
        throw ⟨.argument, s.span .supplied⟩
      return .applyId (← findRef p s c.value)

private def scopeSite (e : Context) (s : Source) : Site :=
  match s.locals with
  | .objects x _ y _ =>
    if x ∈ e.params.names ∨ x ∈ publicNames e ∨ !legal x then .first
    else if y = x ∨ y ∈ e.params.names ∨ y ∈ publicNames e ∨ !legal y then .second
    else .name
  | .shape _ => .shape

private def certify (fuel : Nat) (i : Input) :
    Except Failure {out : Evidence // Checked i out} := do
  let s ← read fuel i.bytes
  let e := i.context
  let p := e.params
  let written ← ensure s .syntax .name (s.render.toUTF8 = i.bytes)
  let accessible ← ensure s .wrongLock .sectionName (e.locks = [])
  let rootMode ← ensure s .unsupported .sectionName (e.mode = .directed)
  let names ← ensure s .scope (scopeSite e s) (Names e s)
  let origin ← given e s
  let link ← resolveCall e s
  let a ← infer p s
  let meaning ← ensure s .expected .expected (Means p s a)
  let out : Evidence := ⟨i, s, a, origin.val, link.val, ledger p s a origin.val link.val⟩
  let fit ← ensure s .height .name (requiredHeight (Footprint.inspect out.forest) ≤ e.height)
  let replay ← ensure s .invalid .argument (out.forest.replay.isSome = true)
  have typed : CheckedTyping (ambient p.level) out.target.term out.target.type :=
    verifyTyping_sound (proof := out.forest) (by
      simp only [verifyTyping, Option.isSome_map]
      exact replay.down)
  have closed : ∀ x ∈ s.locals.names, x ∉ out.exposed := by
    intro x hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, locals⟩ := names.down
    have fresh := locals x (List.mem_append_right _ hx)
    intro h
    have eq : x = e.publicName := List.mem_singleton.mp h
    exact fresh.2 (List.mem_cons.mpr (.inl eq))
  have relation : Elaborates i out :=
    ⟨rfl, written.down, rootMode.down, accessible.down, names.down, meaning.down, origin.property,
      link.property, rfl, closed⟩
  return ⟨out, relation, p.projection.checked p.level, replay.down, fits_of_height fit.down,
    typed, typed.formation⟩

def check (fuel : Nat) (i : Input) : Except Failure Evidence :=
  (certify fuel i).map Subtype.val

variable {fuel : Nat} {i : Input} {out : Evidence}

theorem check_sound (ok : check fuel i = .ok out) : Checked i out := by
  unfold check at ok
  cases cert : certify fuel i with
  | error _ =>
    rw [cert] at ok
    contradiction
  | ok result =>
    rw [cert] at ok
    have h : result.val = out := Except.ok.inj ok
    exact h ▸ result.property

/-- Recompute from the current input. Never reuse a proposed scope, argument,
dependency trace, old proof, time budget verdict or assumption grant. -/
def recheck (fuel : Nat) (i : Input) (proposal : Evidence) : Except Failure Unit :=
  match check fuel i with
  | .error err => .error err
  | .ok fresh =>
    if fresh = proposal then .ok ()
    else
      let stage := if proposal.input != i then Stage.stale
        else if proposal.dependencies != fresh.dependencies then .dependency
        else .invalid
      .error ⟨stage, fresh.source.span .argument⟩

theorem recheck_iff : recheck fuel i out = .ok () ↔ check fuel i = .ok out := by
  unfold recheck
  cases check fuel i <;> simp

theorem recheck_sound (ok : recheck fuel i out = .ok ()) :
    Elaborates i out ∧ CheckedTyping (ambient i.context.params.level) out.target.term out.target.type :=
  let result := check_sound (recheck_iff.mp ok)
  ⟨result.elaborates, result.typing⟩

private theorem positions_sound {off : Nat} {ps : Pieces} {site : Site} {t : Token}
    (mem : (site, t) ∈ positions off ps) :
    ∃ pre post : String, String.join (ps.map Prod.snd) = pre ++ t.text ++ post ∧
      t.span.start = off + pre.utf8ByteSize ∧ t.span.stop = t.span.start + t.text.utf8ByteSize := by
  induction ps generalizing off with
  | nil => simp [positions] at mem
  | cons hd rest ih =>
    obtain ⟨tag, word⟩ := hd
    rw [positions] at mem
    rcases List.mem_cons.mp mem with hit | later
    · cases hit
      exact ⟨"", String.join (rest.map Prod.snd), by simp, by simp, rfl⟩
    obtain ⟨pre, post, eq, start, stop⟩ := ih later
    exact ⟨word ++ pre, post, by simp [eq, String.append_assoc],
      by simpa [Nat.add_assoc] using start, stop⟩

/-- Every preserved source token has a half-open byte span in the
original input. The statement covers punctuation and omitted slots. -/
theorem Elaborates.located (h : Elaborates i out) {site : Site} {t : Token}
    (mem : (site, t) ∈ out.source.tokens) :
    ∃ pre post : String, (pre ++ t.text ++ post).toUTF8 = i.bytes ∧
      t.span.start = pre.utf8ByteSize ∧ t.span.stop = t.span.start + t.text.utf8ByteSize := by
  obtain ⟨pre, post, eq, start, stop⟩ := positions_sound mem
  exact ⟨pre, post, by rw [← eq]; exact h.written, by simpa using start, stop⟩

/-- Both type-only dependencies survive even when the written body is ⋆. -/
theorem Elaborates.annotations (h : Elaborates i out) {x a y b : String}
    (slots : out.source.locals = .objects x a y b) :
    .typeUse .typeX i.context.params.level ∈ out.dependencies ∧
    .typeUse .typeY i.context.params.level ∈ out.dependencies := by
  rw [h.dependencies]
  simp [ledger, slots]

theorem Elaborates.grants (h : Elaborates i out) {r : Instance.Result} {g : Instance.Requirement}
    (origin : out.origin = some r) (needed : g ∈ r.requirements) :
    .hypothesis g ∈ out.dependencies ∧ g ∈ i.context.grants := by
  constructor
  · rw [h.dependencies]
    simp [ledger, origin, needed]
  · have supplied := h.supplied
    cases src : i.context.params.origin with
    | none => simp [Supplied, origin, src] at supplied
    | some d =>
      simp only [Supplied, origin, src] at supplied
      exact supplied.2.2.2.1.granted _ needed

theorem Elaborates.parameter (h : Elaborates i out) :
    .external i.context.params.projection ∈ out.dependencies := by
  rw [h.dependencies]
  simp [ledger]

theorem Elaborates.conversions (h : Elaborates i out) (call : out.action = .applyUnit) :
    .convertArgument ∈ out.dependencies ∧ .convertResult ∈ out.dependencies := by
  rw [h.dependencies]
  simp [ledger, call]

theorem Elaborates.reference (h : Elaborates i out) {r : Ref}
    (useRef : out.action = .keep r ∨ out.action = .applyId r ∨ out.action = .raise r) :
    .localRef r ∈ out.dependencies := by
  rw [h.dependencies]
  rcases useRef with e | e | e <;> cases r <;> simp [e, ledger, Ref.edges]

/-- Popping the section cannot overwrite a visible earlier binding,
even if its full origin differs from the new declaration's key. -/
theorem Elaborates.fresh (h : Elaborates i out) {d : Entry}
    (mem : d ∈ i.context.earlier) (visible : d.visible = true) :
    d.publicName ≠ i.context.publicName := by
  obtain ⟨_, _, _, _, _, _, _, _, unique, _⟩ := h.names
  have fresh := (List.nodup_cons.mp unique).1
  intro eq
  exact fresh (List.mem_filterMap.mpr ⟨d, mem, by simp [Entry.binding, visible, eq]⟩)

/-- The visibility premise of fresh is automatic inside the current file. -/
theorem Elaborates.local_fresh (h : Elaborates i out) {d : Entry}
    (mem : d ∈ i.context.earlier) (here : sameFile d.source.key i.context.current = true) :
    d.publicName ≠ i.context.publicName := by
  obtain ⟨_, _, _, _, _, _, _, _, _, valid, _⟩ := h.names
  have slot := valid d mem
  apply h.fresh mem
  simpa [Entry.valid, here] using (Bool.and_eq_true_iff.mp slot).2

/-- Every earlier entry at the supplied code's address agrees with the
actual declaration used as a hypothesis, even if the entry is hidden. -/
theorem Elaborates.origin_agrees (h : Elaborates i out) {a : Instance.Decl} {d : Entry}
    (supplied : i.context.params.origin = some a) (mem : d ∈ i.context.earlier)
    (eq : address a.key = address d.source.key ∨ address a.key = d.published) :
    a = d.source := by
  have checked := h.supplied
  cases present : out.origin with
  | none => simp [Supplied, supplied, present] at checked
  | some r =>
    simp only [Supplied, supplied, present] at checked
    obtain ⟨_, _, _, _, _, compatible⟩ := checked
    exact compatible.2.2 d mem eq

/-- An entry may be hidden at this use site, but its public address
in its defining file must still be unique among earlier exports. -/
theorem Elaborates.unique_exports (h : Elaborates i out) :
    (i.context.earlier.map Entry.published).Nodup := by
  obtain ⟨_, _, _, _, _, addresses, _⟩ := h.names
  exact (List.nodup_cons.mp addresses.2).2

/-- The hypothesis kept by the ledger is exactly the earlier declaration
at its source or public address. No assumption of compatibility is needed. -/
theorem Elaborates.grant_agrees (h : Elaborates i out) {r : Instance.Result}
    {g : Instance.Requirement} {d : Entry} (origin : out.origin = some r)
    (needed : g ∈ r.requirements) (mem : d ∈ i.context.earlier)
    (eq : address g.declaration.key = address d.source.key ∨
      address g.declaration.key = d.published) :
    g.declaration = d.source ∧ .hypothesis g ∈ out.dependencies ∧ g ∈ i.context.grants := by
  refine ⟨?_, h.grants origin needed⟩
  have supplied := h.supplied
  cases src : i.context.params.origin with
  | none => simp [Supplied, origin, src] at supplied
  | some a =>
    simp only [Supplied, origin, src] at supplied
    obtain ⟨_, _, _, acc, recipe, _⟩ := supplied
    have leaf : r.chain.leaf = Instance.root a := by
      have path := acc.path
      generalize r.chain = c at path ⊢
      cases path with
      | terminal => rfl
      | use _ _ tail _ _ _ => simp at tail
    have actual : g.declaration = a := by
      simp [Instance.Result.requirements, recipe, leaf] at needed
      rw [needed]
      rfl
    rw [actual] at eq ⊢
    exact h.origin_agrees src mem eq

/-- Every call has a fresh specialized identity in the ordered environment
at exactly the level on the occurrence. Keep the full transitive trace. -/
theorem Elaborates.callee (h : Elaborates i out) {c : Call}
    (useCall : out.source.invocation = some c) :
    ∃ l, out.link = some l ∧
      (i.context.earlier.map Entry.source).drop l.position =
        l.result.input.current :: l.result.input.earlier ∧
      (i.context.earlier.map Entry.binding)[l.position]? = some (some c.qualified) ∧
      l.result.input.current.key.options = optionsFor c.typeArg ∧
      Instance.Accepted l.result.input.earlier l.result.input.current [c.level]
        i.context.height [] l.result ∧ l.result.recipe = .identity c.level ∧
      (fileOf i.context.current :: fileRoute l.result).Nodup ∧
      .direct l.result.input.current.key [c.level] ∈ out.dependencies := by
  have imported := h.imported
  cases link : out.link with
  | none => simp [Imported, useCall, link] at imported
  | some l =>
    simp only [Imported, useCall, link] at imported
    obtain ⟨_, _, pos, name, _, license, instanceOK, recipe, route, _⟩ := imported
    refine ⟨l, rfl, pos, name, license, instanceOK, recipe, route, ?_⟩
    have values : l.result.input.values = [c.level] := congrArg Instance.Input.values instanceOK.input
    rw [h.dependencies]
    simp [ledger, link, values]

/-- The judgment at a caller-selected action follows from a projection of
the successful run. The result uses the caller's own prefix and level. -/
theorem check_action {a : Action} (ok : (check fuel i).toOption.map Evidence.action = some a) :
    let p := i.context.params
    CheckedTyping (ambient p.level) (a.target p.level p.projection).term
      (a.target p.level p.projection).type := by
  cases run : check fuel i with
  | error => simp [run, Except.toOption] at ok
  | ok result =>
    have action : result.action = a := by simpa [run, Except.toOption] using ok
    have checked := check_sound run
    have typed := checked.typing
    unfold Evidence.target at typed
    rw [action, checked.elaborates.input] at typed
    exact typed

theorem recheck_input (ok : recheck fuel i out = .ok ()) : out.input = i :=
  (recheck_sound ok).1.input

/-- A proposal cannot be accepted for two different snapshots, even if
they select definitionally equal C1 terms. -/
theorem same_input {j : Input} {otherFuel : Nat} (old : check fuel i = .ok out)
    (now : recheck otherFuel j out = .ok ()) : i = j :=
  (check_sound old).elaborates.input.symm.trans (recheck_input now)

/-- Even though x and y have definitionally the same type, an accepted
proposal for the written x cannot use the other binder in its proof. -/
theorem Elaborates.no_swap (h : Elaborates i out) {x a y b : String}
    (locals : out.source.locals = .objects x a y b)
    (body : out.source.body = .variable x) : out.action ≠ .keep .y := by
  intro wrong
  have meaning := h.meaning
  rw [wrong] at meaning
  have swap := meaning.2.2
  simp [Ref.name, Locals.names, locals, body] at swap
  obtain ⟨_, _, _, _, _, _, _, _, _, _, unique, _⟩ := h.names
  have distinct : [x, y].Nodup := by
    have right := (List.nodup_append.mp unique).2.1
    simpa [locals, Locals.names] using right
  simp [swap] at distinct

/-- Inference of a missing type argument is licensed by the callee's
profile. The argument must resolve to a prefix or section variable of the
known decoding. Neither Unit nor an arbitrary written expression suffices. -/
theorem Elaborates.omission (h : Elaborates i out) {c : Call}
    (call : out.source.invocation = some c) (missing : c.typeArg = .omitted) :
    ∃ r, out.action = .applyId r ∧ c.level = i.context.params.level ∧
      c.value = r.name i.context.params out.source.locals ∧
      .codeArgument c.level .omitted (.named i.context.params.code) ∈ out.dependencies ∧
      ∃ l, out.link = some l ∧
        l.result.input.current.key.options = ["transparent", "implicit:A"] := by
  have meaning := h.meaning
  have expr : out.source.body = .call c := by
    unfold Source.invocation at call
    split at call <;> simp_all
  cases action : out.action <;> rw [action] at meaning
  case applyId r =>
    have resolved := meaning.2.2
    simp only [Calls, call] at resolved
    obtain ⟨l, used, _, _, options, _⟩ := h.callee call
    rw [missing] at options
    refine ⟨r, rfl, resolved.1, resolved.2.1, ?_, l, used, options⟩
    rw [h.dependencies]
    simp [ledger, call, missing]
  case line =>
    have line := meaning.2
    split at line <;> simp_all
  all_goals simp [Means, Calls, call, missing, expr] at meaning

end RzkSource.C1.Section
