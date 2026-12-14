import RzkSource.ProjectSyntax
import RzkSource.Correspondence

/-!
# G0.1 grammar and resolution for an importing client
-/

namespace RzkSource.Project
open RzkCore
open Grammar

/-- A complete client token stream is an import, a declaration prefix ending
at the callee, and the level and arguments of that call. -/
inductive ClientGrammar : List Token → Application → Prop where
  | mk {ts k afterImport m afterModule d afterHead f l beforeLevel i beforeClose
      r beforeFirst x beforeSecond y} :
      Mark "import" ts k afterImport →
      Name afterImport m afterModule →
      Definition afterModule d afterHead →
      d.body.result = .ref f →
      Mark "[" afterHead l beforeLevel →
      Name beforeLevel i beforeClose →
      Mark "]" beforeClose r beforeFirst →
      Name beforeFirst x beforeSecond →
      Name beforeSecond y [] →
      ClientGrammar ts ⟨m, d, f, i, x, y⟩

/-- The original token spans describe the prefix ending at the head. The
complete declaration and λ have hulls extending through the second argument. -/
structure ClientSource (code : ByteArray) (a : Application) : Prop where
  lexes : ∃ tokens, Lexes code tokens ∧ ClientGrammar tokens a
  declarationSpan : a.decl.span = ⟨a.prefixDecl.span.start, a.second.span.stop⟩
  bodySpan : a.decl.body.span = ⟨a.prefixDecl.body.span.start, a.second.span.stop⟩

theorem application_sound {code a} (ok : application code = .ok a) : ClientSource code a := by
  unfold application at ok
  obtain ⟨tokens, lexed, step⟩ := Ordinary.bind_ok ok
  obtain ⟨k, _, step⟩ := Ordinary.bind_ok step
  obtain ⟨m, _, step⟩ := Ordinary.bind_ok step
  obtain ⟨p, _, step⟩ := Ordinary.bind_ok step
  cases head : p.value.body.result <;> simp only [head] at step <;> try contradiction
  next f =>
    obtain ⟨l, _, step⟩ := Ordinary.bind_ok step
    obtain ⟨i, _, step⟩ := Ordinary.bind_ok step
    obtain ⟨r, _, step⟩ := Ordinary.bind_ok step
    obtain ⟨x, _, step⟩ := Ordinary.bind_ok step
    obtain ⟨y, _, done⟩ := Ordinary.bind_ok step
    cases tail : y.rest <;> simp only [tail] at done <;> try contradiction
    cases done
    exact ⟨⟨tokens, lex_sound lexed, .mk k.valid m.valid p.valid head l.valid i.valid
      r.valid x.valid (tail ▸ y.valid)⟩, rfl, rfl⟩

/-- Resolve both written arguments in the same λ scope, with the inner
binder at index zero. The imported body remains at the head of the call. -/
inductive ClientBody (level : String) (first second : Token) (fn : Expr) :
    List Binder → Expr → Prop where
  | call {outer inner A B i j} :
      ResolvesAtom level [] outer.annotation A →
      inner.name.text ∉ [outer.name.text] →
      ResolvesAtom level [outer.name.text] inner.annotation B →
      ResolvesAtom level [inner.name.text, outer.name.text] (.ref first) (.var i) →
      ResolvesAtom level [inner.name.text, outer.name.text] (.ref second) (.var j) →
      ClientBody level first second fn [outer, inner]
        (.lam A (.lam B (.app (.app fn (.var i)) (.var j))))

/-- A client has separate level, Π and λ scopes. The earlier export is
visible at the callee unless it is shadowed by the export or a λ binder. -/
structure ClientResolves (a : Application) (name : String) (fn : Expr) (claim : Claim) : Prop where
  level : a.level.text = a.decl.level.text
  callee : a.callee.text = name
  exportFresh : a.decl.name.text ≠ name
  bindersFresh : ∀ b ∈ a.decl.body.binders, b.name.text ≠ name
  typeArity : a.decl.type.binders.length = 2
  type : ResolvesScope a.decl.level.text .pi a.decl.type.result [] a.decl.type.binders claim.type
  body : ClientBody a.decl.level.text a.first a.second fn a.decl.body.binders claim.body

private theorem argument_shape {level : String} {x : Token} {bs : List Binder}
    {outer inner : Binder} {term : Expr} (binders : bs = [outer, inner])
    (res : ResolvesScope level .lam (.ref x) [] bs term) :
    ∃ A B i, term = .lam A (.lam B (.var i)) ∧ ResolvesAtom level [] outer.annotation A ∧
      inner.name.text ∉ [outer.name.text] ∧ ResolvesAtom level [outer.name.text] inner.annotation B ∧
      ResolvesAtom level [inner.name.text, outer.name.text] (.ref x) (.var i) := by
  subst bs
  cases res with
  | binder _ anno tail =>
    cases tail with
    | binder fresh anno' tail =>
      cases tail with
      | result arg =>
        cases arg with
        | var found => exact ⟨_, _, _, rfl, anno, fresh, anno', .var found⟩

theorem Application.resolve_sound {a name fn claim}
    (ok : Application.resolve a name fn = .ok claim) : ClientResolves a name fn claim := by
  unfold Application.resolve at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i level
  split at ok <;> try contradiction
  rename_i callee
  split at ok <;> try contradiction
  rename_i shadow
  obtain ⟨left, _, step⟩ := Ordinary.bind_ok ok
  obtain ⟨right, _, done⟩ := Ordinary.bind_ok step
  have arity : a.decl.body.binders.length = 2 := left.property.bodyArity
  obtain ⟨outer, inner, binders⟩ : ∃ outer inner, a.decl.body.binders = [outer, inner] := by
    cases binders : a.decl.body.binders with
    | nil => simp [binders] at arity
    | cons outer rest =>
      cases rest with
      | nil => simp [binders] at arity
      | cons inner rest =>
        cases rest with
        | nil => exact ⟨outer, inner, rfl⟩
        | cons other rest => simp [binders] at arity
  have firstRes := left.property.body
  have secondRes := right.property.body
  change ResolvesScope a.decl.level.text .lam (.ref a.first) [] a.decl.body.binders
    left.val.body at firstRes
  change ResolvesScope a.decl.level.text .lam (.ref a.second) [] a.decl.body.binders
    right.val.body at secondRes
  obtain ⟨A, B, i, firstTerm, outerAnno, fresh, innerAnno, firstArg⟩ :=
    argument_shape binders firstRes
  obtain ⟨_, _, j, secondTerm, _, _, _, secondArg⟩ := argument_shape binders secondRes
  rw [firstTerm, secondTerm] at done
  cases done
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, not_or] at shadow
  refine ⟨Decidable.of_not_not level, Decidable.of_not_not callee, shadow.1,
    fun b hb heq => shadow.2 ⟨b, hb, heq⟩, left.property.typeArity, left.property.type, ?_⟩
  change ClientBody a.decl.level.text a.first a.second fn a.decl.body.binders
    (.lam A (.lam B (.app (.app fn (.var i)) (.var j))))
  exact binders.symm ▸ ClientBody.call outerAnno fresh innerAnno firstArg secondArg

end RzkSource.Project
