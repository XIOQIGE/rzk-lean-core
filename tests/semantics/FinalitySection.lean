import Semantics.FinalitySection

open RzkCore RzkCore.SourceReplay RzkCore.Verify Semantics Semantics.FinalitySection
universe u v w
variable {i : SourceFiles.Input} {p : Plan} {r : Request} {c : Program}
  {ds : List CheckedDeclaration} {M : CCTTWithShapes.{u,v,w}}

/- A consumer needs no prior success of a semantic lookup. -/
example (ok : Verify.run i p r c = .ok ds) (I : ModelInterpretation M limits)
    (sound : IsSoundModel I) :
    ∃ G : InterpretedContext M.toSplitComprehensionCat, ∃ A : M.Ty G.1,
      ∃ s : Section M.toSplitComprehensionCat A,
        extract I r = some ⟨G, A, s⟩ ∧ I.interpCtx emptyCtx = some G ∧
        I.interpType emptyCtx G r.root.ty = some A ∧
        I.interpOtherTerm emptyCtx G A r.root.value = some s ∧
        M.compSubst (M.proj A) s.val = M.idSubst G.1 := by
  obtain ⟨G, A, s, e, ready, t, a, _, h⟩ := (run_section ok).sectionOf I sound
  exact ⟨G, A, s, e, ready.1, t, a, h⟩

/- Missing interpretation at the very same type or term precludes
simultaneous verifier success and model soundness. -/
example (ok : Verify.run i p r c = .ok ds) (I : ModelInterpretation M limits)
    (missing : extract I r = none) : ¬ IsSoundModel I := by
  intro sound
  obtain ⟨_, _, _, someResult, _⟩ := (run_section ok).sectionOf I sound
  rw [missing] at someResult
  contradiction

example (checked : {ds // Result.{u,v,w} i p r c ds}) (d : CheckedDeclaration)
    (hd : d ∈ checked.val) :
    ReplaySupport limits d.footprint.proofDeps ∧
    ReplaySupport limits d.footprint.conversionDeps ∧ d.reportedAssumptions = [] :=
  checked.property.verified.support d hd

example (checked : {ds // Result.{u,v,w} i p r c ds}) :
    ∃ e ∈ r.earlier, e.site.id.name = "FunExt" ∧
      ∃ B b, r.root.ty = .pi e.value B ∧ r.root.value = .lam e.value b :=
  checked.property.shape.binder
