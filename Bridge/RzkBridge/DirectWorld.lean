import RzkBridge.DirectExtension
import RzkBridge.DirectInterval
import RzkBridge.DirectApplication

/-!
# A single evaluator for direct-section derivations

A context can be handled by one local chart, including charts for
extended telescopes, or by the generic evaluator. All judgments at the
same raw context use the same choice. Each local proof must establish
that its own computed chart is the one found there.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct

universe u
noncomputable section

structure World (μ : Cardinal.{u}) (L : UniverseLimits) where
  H : OrdinalHierarchy μ L.height
  large : μ.IsInaccessible
  hints : Terms.Hints
  atlas : Horizontal.Atlas μ
  faces : Restricted.Faces atlas
  base : CubeCtx → TopeCtx → BisimplicialSet.{u}
  charts : Program μ

namespace World

variable {μ : Cardinal.{u}} {L : UniverseLimits} (W : World μ L)

abbrev main := Restricted.model W.H W.large W.hints W.faces W.base

def atContext (ctx : Context) : PartialInterpretation (ordinary μ) L :=
  if (W.charts ctx).isSome then interpret L W.H W.charts else W.main

def model : PartialInterpretation (ordinary μ) L :=
  { W.main with
    interpCtx ctx := (W.atContext ctx).interpCtx ctx
    interpType ctx := (W.atContext ctx).interpType ctx
    interpOtherTerm ctx := (W.atContext ctx).interpOtherTerm ctx
    interpCoercion ctx := (W.atContext ctx).interpCoercion ctx }

private theorem terms (ctx : Context) (G : InterpretedContext (ordinary μ).toSplitComprehensionCat)
    (X : (ordinary μ).Ty G.1) (a : Expr) (v : Section (ordinary μ).toSplitComprehensionCat X) :
    W.model.TermDenotes ctx G X a v ↔ (W.atContext ctx).TermDenotes ctx G X a v := by
  cases a <;> try rfl
  unfold atContext
  split <;> rfl

private theorem small (ctx : Context) (i : Fin L.height)
    {B : (ordinary μ).Ctx} (X : (ordinary μ).Ty B) :
    (W.atContext ctx).universes.Small i X ↔ W.main.universes.Small i X := by
  by_cases h : (W.charts ctx).isSome = true
  · have e : W.atContext ctx = interpret L W.H W.charts := ite_eq_left h
    rw [e]
    rfl
  · have e : W.atContext ctx = W.main := ite_eq_right h
    rw [e]

theorem at_context (j : Judgment) :
    W.model.Valid j ↔ (W.atContext j.context).Valid j := by
  cases j <;> simp only [Judgment.context, PartialInterpretation.Valid, terms, small]
  all_goals simp only [PartialInterpretation.ContextReady, model]

variable {W} {j : Judgment} {P Q : Program μ} {H : OrdinalHierarchy μ L.height}

private theorem same_term {ctx : Context} (e : P ctx = Q ctx)
    (G : InterpretedContext (ordinary μ).toSplitComprehensionCat)
    (X : (ordinary μ).Ty G.1) (a : Expr) (v : Section (ordinary μ).toSplitComprehensionCat X) :
    (interpret L H P).TermDenotes ctx G X a v ↔
      (interpret L H Q).TermDenotes ctx G X a v := by
  cases a <;> simp only [PartialInterpretation.TermDenotes, interpret, operations, e]

theorem same (e : P j.context = Q j.context) :
    (interpret L H P).Valid j ↔ (interpret L H Q).Valid j := by
  cases j <;> simp only [Judgment.context] at e <;>
    simp only [PartialInterpretation.Valid, same_term e] <;>
    simp only [PartialInterpretation.ContextReady, interpret, operations, e]

theorem ordinary_at (h : W.charts j.context = none) : W.model.Valid j ↔ W.main.Valid j := by
  rw [at_context, atContext, h]
  rfl

theorem local_at (h : W.charts j.context = P j.context) (hit : (P j.context).isSome) :
    W.model.Valid j ↔ (interpret L W.H P).Valid j := by
  rw [at_context, atContext, ite_eq_left (h ▸ hit : (W.charts j.context).isSome)]
  exact same h

/-- A higher priority chart cannot silently replace a different
chart when transporting a judgment. -/
theorem same_chart {ctx : Context} (hit : W.charts ctx = P ctx)
    (live : (P ctx).isSome) (eq : j.context = ctx) :
    W.model.Valid j ↔ (interpret L W.H P).Valid j :=
  local_at (eq.symm ▸ hit) (by rw [eq]; exact live)

open IntervalCoercion PointedDomain

section Bounded

variable {κ : Cardinal.{0}} (K : OrdinalHierarchy κ 3) (hκ : κ.IsInaccessible)
    (C : BisimplicialSet.{0})

abbrev pointedProgram : Program κ :=
  Application.program hκ (X K hκ C) (Y K hκ C) (body K hκ C)

/-- The two regression families have disjoint context keys. -/
def joined : Program κ := fun ctx =>
  (Interval.program K ctx).orElse fun _ => pointedProgram K hκ C ctx

theorem joined_full : joined K hκ C Γz = Interval.program K Γz := by
  simp [joined, Interval.program]

theorem joined_face : joined K hκ C Interval.onFace = Interval.program K Interval.onFace := by
  have ne : Interval.onFace ≠ Γz := by decide
  simp [joined, Interval.program, ne]

theorem joined_pointed :
    joined K hκ C PointedSyntax.Γ = pointedProgram K hκ C PointedSyntax.Γ := by
  have n : PointedSyntax.Γ ≠ Γz := by decide
  have e : PointedSyntax.Γ ≠ Interval.onFace := by decide
  simp [joined, Interval.program, n, e]

/-- One bounded world for both source-facing controls. Ordinary
judgments at all other contexts still use the generic evaluator. -/
def bounded : World κ PointedSyntax.L where
  H := K
  large := hκ
  hints _ _ := none
  atlas := ⟨fun _ _ => none, fun _ _ _ _ => none⟩
  faces _ _ _ := none
  base _ _ := C
  charts := joined K hκ C

end Bounded

abbrev formed (W : World μ L) := Formation.model W.H W.large W.base
abbrev typed (W : World μ L) := Terms.model W.H W.large W.hints W.base
abbrev pasted (W : World μ L) := Horizontal.model W.H W.large W.hints W.atlas W.base
abbrev projected (W : World μ L) := Projected.model W.H W.large W.hints W.atlas W.base

variable {ctx : Context} {G : Tel μ} {X : RealizedTable μ μ G.1}
    {a : Expr} {v : Section (ordinalSplit μ) X}

private theorem from_form (e : W.formed.TermDenotes ctx G X a v) :
    W.typed.TermDenotes ctx G X a v := by
  cases a <;> first | exact e | cases e

private theorem from_term (e : W.typed.TermDenotes ctx G X a v) :
    W.pasted.TermDenotes ctx G X a v := by
  cases a <;> first | exact e | cases e

theorem formation (e : W.formed.Valid j) : W.typed.Valid j := by
  cases j <;> try exact e
  case hasType =>
    obtain ⟨G, ok, T, h, x, a⟩ := e
    exact ⟨G, ok, T, h, x, from_form a⟩
  all_goals
    obtain ⟨G, ok, T, h, x, a, b⟩ := e
    exact ⟨G, ok, T, h, x, from_form a, from_form b⟩

theorem typing (e : W.typed.Valid j) : W.pasted.Valid j := by
  cases j <;> try exact e
  case hasType =>
    obtain ⟨G, ok, T, h, x, a⟩ := e
    exact ⟨G, ok, T, h, x, from_term a⟩
  all_goals
    obtain ⟨G, ok, T, h, x, a, b⟩ := e
    exact ⟨G, ok, T, h, x, from_term a, from_term b⟩

theorem lift_paste (e : W.pasted.Valid j) : W.main.Valid j :=
  Restricted.lifted (Projected.lifted e)

theorem lift_term (e : W.typed.Valid j) : W.main.Valid j :=
  lift_paste (typing e)

theorem lift_form (e : W.formed.Valid j) : W.main.Valid j :=
  lift_term (formation e)

section Controls

variable {κ : Cardinal.{0}} (K : OrdinalHierarchy κ 3) (hκ : κ.IsInaccessible)
    (C : BisimplicialSet.{0}) {q : Judgment}

theorem at_full (e : q.context = Γz) :
    (bounded K hκ C).model.Valid q ↔
      (interpret PointedSyntax.L K (Interval.program K)).Valid q :=
  same_chart (W := bounded K hκ C) (ctx := Γz) (joined_full K hκ C)
    (by rw [(Interval.select_full K).found]; rfl) e

theorem at_face (e : q.context = Interval.onFace) :
    (bounded K hκ C).model.Valid q ↔
      (interpret PointedSyntax.L K (Interval.program K)).Valid q :=
  same_chart (W := bounded K hκ C) (ctx := Interval.onFace) (joined_face K hκ C)
    (by rw [(Interval.select_face K).found]; rfl) e

theorem at_pointed (e : q.context = PointedSyntax.Γ) :
    (bounded K hκ C).model.Valid q ↔ (Pointed.model K hκ C).Valid q :=
  same_chart (W := bounded K hκ C) (ctx := PointedSyntax.Γ) (joined_pointed K hκ C)
    (by simp [Application.program]) e

end Controls

/-- A nonempty chart selected for one raw context cannot justify
a term in a different context unless the program selects it there too. -/
theorem selected_chart {ctx : Context} {ops : LocalOps G}
    (hit : W.charts ctx = P ctx) (choice : Selected L P ctx ops) (e : j.context = ctx) :
    W.model.Valid j ↔ (interpret L W.H P).Valid j :=
  same_chart hit (by rw [choice.found]; rfl) e

theorem type_at (hit : W.charts ctx = P ctx) (live : (P ctx).isSome) :
    W.model.interpType ctx G a = (interpret L W.H P).interpType ctx G a := by
  change (W.atContext ctx).interpType ctx G a = _
  rw [atContext, ite_eq_left (by rw [hit]; exact live)]
  simp only [interpret, operations, hit]

theorem term_at (hit : W.charts ctx = P ctx) (live : (P ctx).isSome) :
    W.model.interpOtherTerm ctx G X a = (interpret L W.H P).interpOtherTerm ctx G X a := by
  change (W.atContext ctx).interpOtherTerm ctx G X a = _
  rw [atContext, ite_eq_left (by rw [hit]; exact live)]
  simp only [interpret, operations, hit]

theorem coercion_at {Y : RealizedTable μ μ G.1}
    (hit : W.charts ctx = P ctx) (live : (P ctx).isSome) :
    W.model.interpCoercion ctx G X Y a = (interpret L W.H P).interpCoercion ctx G X Y a := by
  change (W.atContext ctx).interpCoercion ctx G X Y a = _
  rw [atContext, ite_eq_left (by rw [hit]; exact live)]
  simp only [interpret, operations, hit]

/-- Add a fallback chart without replacing any existing chart. -/
def add (W : World μ L) (P : Program μ) : World μ L :=
  { W with charts := fun ctx => (W.charts ctx).orElse fun _ => P ctx }

theorem added (empty : W.charts j.context = none) (live : (P j.context).isSome) :
    (W.add P).model.Valid j ↔ (interpret L W.H P).Valid j :=
  local_at (W := W.add P) (by simp [add, empty]) live

private theorem inhabited {I : PartialInterpretation (ordinary μ) L}
    (h : I.Valid j) : (I.interpCtx j.context).isSome := by
  cases j
  case isContext =>
    obtain ⟨G, ok⟩ := h
    simp [Judgment.context, ok.1]
  all_goals
    obtain ⟨G, ok, _⟩ := h
    simp [Judgment.context, ok.1]

theorem preserve (unused : ∀ ctx, (P ctx).isSome → W.main.interpCtx ctx = none)
    (h : W.model.Valid j) : (W.add P).model.Valid j := by
  cases e : W.charts j.context with
  | none =>
    have valid := (ordinary_at e).mp h
    have absent : P j.context = none := by
      cases t : P j.context with
      | none => rfl
      | some z =>
        have bad := inhabited valid
        rw [unused _ (by rw [t]; rfl)] at bad
        cases bad
    exact (ordinary_at (W := W.add P) (j := j) (by simp [add, e, absent])).mpr valid
  | some s =>
    have live : (W.charts j.context).isSome := by rw [e]; rfl
    have y := (local_at (W := W) (j := j) rfl live).mp h
    exact (local_at (W := W.add P) (j := j) (by simp [add, e]) live).mpr y

open Restricted.Extension

private theorem no_restriction (W : World μ L) {A a : Expr} {φ : Tope} {Γ : TyCtx}
    (e : ctx.types = (.id, .restrict A φ a) :: Γ) :
    W.main.interpCtx ctx = none := by
  change Formation.telescope W.H W.large (W.base ctx.cubes ctx.topes) ctx.types = none
  rw [e, Formation.telescope]
  cases Formation.telescope W.H W.large (W.base ctx.cubes ctx.topes) Γ <;> rfl

theorem preserve_extension {φ : Tope} {atlas : Horizontal.Atlas μ} {c : Restricted.Cut atlas ctx G φ}
    {v : Section (ordinalSplit μ) (X.reindex c.i)} {A a : Expr} (h : W.model.Valid j) :
    (W.add (program W.H W.large W.hints c X v A a)).model.Valid j := by
  apply preserve _ h
  intro δ found
  unfold program at found
  split at found
  · subst δ
    exact no_restriction _ rfl
  · split at found
    · subst δ
      exact no_restriction _ rfl
    · cases found

/-- The same interpretation validates formation and forgetting in
the old context and application and boundary in the extension.
All judgments validated before adding this chart are preserved. -/
theorem install {A a : Expr} {φ : Tope} {l : Level}
    (r : Restricted.Rule W.H W.large W.hints W.faces W.base ctx A φ a l)
    (scope : (Expr.restrict A φ a).checkScope ctx.cubes ctx.types.length = true)
    (old : W.charts ctx = none)
    (empty : W.charts (extended ctx A φ a) = none)
    (face : W.charts ((extended ctx A φ a).withFace φ) = none) :
    let δ := extended ctx A φ a
    let R := Expr.restrict A φ a
    let z := castVar A φ a
    ∃ (G : Tel μ) (c : Restricted.Cut W.atlas ctx G φ)
      (X : RealizedTable μ μ G.1) (v : Section (ordinalSplit μ) (X.reindex c.i)),
      Restricted.build W.H W.large W.hints W.faces W.base ctx G A φ a = some (c.output X v) ∧
      let J := (W.add (program W.H W.large W.hints c X v A a)).model
      (∀ j, W.model.Valid j → J.Valid j) ∧
      J.Valid (.isType ctx R l) ∧ J.Valid (.subType ctx R A (.lam R (.var 0))) ∧
      J.Valid (.hasType δ (.var 0) (weak R)) ∧
      J.Valid (.subType δ (weak R) (weak A) (.lam (weak R) (.var 0))) ∧
      J.Valid (.hasType δ z (weak A)) ∧ J.Valid (.convTerm (δ.withFace φ) z (weak a) (weak A)) := by
  obtain ⟨G, c, X, v, _, _, build, _, ⟨_, t⟩, ⟨_, b⟩, u, f⟩ := sound r scope
  let Q := program W.H W.large W.hints c X v A a
  have preserveAll : ∀ j, W.model.Valid j → (W.add Q).model.Valid j :=
    fun _ e => preserve_extension e
  have full : (Q (extended ctx A φ a)).isSome := by simp [Q, program]
  have cut : (Q ((extended ctx A φ a).withFace φ)).isSome := by
    unfold Q program
    split <;> simp
  refine ⟨G, c, X, v, build, preserveAll, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply preserveAll
    apply (ordinary_at _).mpr
    swap
    · exact old
    exact r.sound.1.2
  · apply preserveAll
    apply (ordinary_at _).mpr
    swap
    · exact old
    exact r.sound.2.2
  · apply (added (W := W) (P := Q) _ _).mpr u <;> assumption
  · apply (added (W := W) (P := Q) _ _).mpr f <;> assumption
  · apply (added (W := W) (P := Q) _ _).mpr t <;> assumption
  · apply (added (W := W) (P := Q) _ _).mpr b <;> assumption

end World
end
end RzkBridge.Direct
