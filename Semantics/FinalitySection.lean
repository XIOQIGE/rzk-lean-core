import RzkCore.Verify
import Semantics.Soundness

/-!
# Section of the checked BR-1 constant-finality proof

The capture and finite elaboration plan are explicit trusted inputs. The
interpretation must be sound at the verifier's actual fixed limits. No claim
is made that a particular model supplies it, or that the syntactic function
has already been identified with a functor of complete Segal spaces.
-/

namespace Semantics.FinalitySection
open RzkCore RzkCore.SourceReplay RzkCore.Verify

/-- The actual first binder is the value of the earlier FunExt entry.
This identifies a parameter without supplying an inhabitant. -/
structure RootShape (r : Request) : Prop where
  name : r.root.site.id.name = rootName
  revision : r.root.site.id.revision = "d171b847b3e968dcc04bd3b42903b78b03f4ca1d"
  path : r.root.site.id.modulePath = "src/categories/01-final-objects.rzk.md"
  binder : ∃ e ∈ r.earlier, e.site.id.name = "FunExt" ∧
    ∃ B b, r.root.ty = .pi e.value B ∧ r.root.value = .lam e.value b

private theorem guarded {a : Prop} [Decidable a] {u : Unit} :
    (guard a : Option Unit) = some u ↔ a := by
  cases u
  by_cases h : a <;> simp [guard, h, failure]

theorem rootShape {i : SourceFiles.Input} {p : Plan} {r : Request}
    (h : prepare i p = some r) : RootShape r := by
  simp only [prepare, bind, Option.bind_eq_some_iff, guarded, exists_const] at h
  obtain ⟨same, _, rev, _, _, _, _, _, _, _, entries, _, h⟩ := h
  cases entries with
  | nil => contradiction
  | cons root earlier =>
    simp only [Option.bind_eq_some_iff, guarded, exists_const] at h
    obtain ⟨⟨name, revision, path⟩, fe, found, h⟩ := h
    change earlier.find? (fun e => e.site.id.name == "FunExt") = some fe at found
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, guarded, exists_const, pure, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    have funextName := List.find?_some found
    exact ⟨name, revision.trans ((congrArg SourceFiles.Manifest.revision same).symm.trans rev),
      path, fe, List.mem_of_find?_eq_some found, eq_of_beq funextName, _, _,
      by assumption, by assumption⟩

universe u v w

variable {M : CCTTWithShapes.{u,v,w}}

def emptyCtx : Context := ⟨[], [], []⟩

/-- Read the interpreted context, type and section of the submitted root.
The prepared root is a lambda, so the non-variable evaluator applies. -/
def extract (I : ModelInterpretation M limits) (r : Request) :
    Option (Σ G : InterpretedContext M.toSplitComprehensionCat,
      InterpretedTerm M.toSplitComprehensionCat G.1) :=
  match I.interpCtx emptyCtx with
  | none => none
  | some G =>
    match I.interpType emptyCtx G r.root.ty with
    | none => none
    | some A =>
      match I.interpOtherTerm emptyCtx G A r.root.value with
      | none => none
      | some a => some ⟨G, A, a⟩

/-- The actual semantic lookup succeeds and its value is a section over
the interpreted empty context of the file's own root type. -/
def Interpreted (I : ModelInterpretation M limits) (r : Request) : Prop :=
  ∃ G : InterpretedContext M.toSplitComprehensionCat, ∃ A : M.Ty G.1,
    ∃ s : Section M.toSplitComprehensionCat A,
      extract I r = some ⟨G, A, s⟩ ∧ I.ContextReady emptyCtx G ∧
      I.interpType emptyCtx G r.root.ty = some A ∧
      I.interpOtherTerm emptyCtx G A r.root.value = some s ∧
      I.TermDenotes emptyCtx G A r.root.value s ∧
      M.compSubst (M.proj A) s.val = M.idSubst G.1

variable {i : SourceFiles.Input} {p : Plan} {r : Request} {c : Program}
  {ds : List CheckedDeclaration}

/-- Only soundness of the chosen interpretation at the BR-1 verifier's
limits is assumed. Neither success of a semantic lookup nor a section is input. -/
theorem interpreted (vfy : Verified i p r ds) (I : ModelInterpretation M limits)
    (sound : IsSoundModel I) : Interpreted I r := by
  have raw : Derivable limits r.root.goal := (vfy.prepared vfy.source).2
  obtain ⟨G, A, ready, ty, s, den⟩ := I.section_of_valid (sound raw)
  obtain ⟨_, _, _, _, _, _, lam⟩ := (rootShape vfy.source).binder
  have term : I.interpOtherTerm emptyCtx G A r.root.value = some s := by
    rw [lam] at den ⊢
    exact den
  refine ⟨G, A, s, ?_, ready, ty, term, den, s.property⟩
  change I.ContextReady emptyCtx G at ready
  change I.interpType emptyCtx G r.root.ty = some A at ty
  simp [extract, ready.1, ty, term]

/-- Retain all inputs, exact verified declarations, root and transitive
report together with the conditional statement for this very run. -/
structure Result (i : SourceFiles.Input) (p : Plan) (r : Request) (c : Program)
    (ds : List CheckedDeclaration) : Prop where
  ran : Verify.run i p r c = .ok ds
  verified : Verified i p r ds
  shape : RootShape r
  sectionOf : ∀ {N : CCTTWithShapes.{u,v,w}} (I : ModelInterpretation N limits),
    IsSoundModel I → Interpreted I r

theorem run_section (ok : Verify.run i p r c = .ok ds) : Result.{u,v,w} i p r c ds :=
  let vfy := Verify.run_sound ok
  ⟨ok, vfy, rootShape vfy.source, interpreted vfy⟩

/-- Proof-carrying view of the same executable. It does not run an
interpreter or change the rejection behavior. -/
def certify (i : SourceFiles.Input) (p : Plan) (r : Request) (c : Program) :
    Except Failure {ds // Result.{u,v,w} i p r c ds} :=
  match ok : Verify.run i p r c with
  | .error e => .error e
  | .ok ds => .ok ⟨ds, run_section ok⟩

/-- Erasing the conditional result preserves every success and failure. -/
theorem certify_eq_run (i : SourceFiles.Input) (p : Plan) (r : Request) (c : Program) :
    (certify.{u,v,w} i p r c).map Subtype.val = Verify.run i p r c := by
  unfold certify
  split <;> rename_i h <;> exact h.symm

end Semantics.FinalitySection
