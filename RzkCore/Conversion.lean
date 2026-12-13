import RzkCore.TopeElimination

/-!
# Typed invariant conversion

The `typeEq` and `termEq` judgments close the primitive comparisons under
typed equivalence and congruence. Type equality records a single classifier.
Typing transport preserves the expression for the heads allowed by
`Expr.transportTarget`. Explicit casts remain available for all targets.
Both operations require invariant equality of the two types.
-/

namespace RzkCore

private theorem Derivable.equalityFormation {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) :
    match j with
    | .typeEq Γ A B l => Derivable limits (.isType Γ A l) ∧ Derivable limits (.isType Γ B l)
    | .termEq Γ a b A => Derivable limits (.hasType Γ a A) ∧ Derivable limits (.hasType Γ b A)
    | _ => True := by
  induction h
  case typeEqStep hA hB _ _ _ _ => exact ⟨hA, hB⟩
  case termEqStep ha hb _ _ _ _ => exact ⟨ha, hb⟩
  case typeSymm _ ih => exact ⟨ih.2, ih.1⟩
  case typeTrans _ _ ihAB ihBC => exact ⟨ihAB.1, ihBC.2⟩
  case termSymm _ ih => exact ⟨ih.2, ih.1⟩
  case termTrans _ _ ihab ihbc => exact ⟨ihab.1, ihbc.2⟩
  case codeCongr hA hB _ _ _ _ _ _ => exact ⟨hA, hB⟩
  case typeEqCodes _ ih => exact ⟨.memberOfType ih.1, .memberOfType ih.2⟩
  case typeEqLift _ hBound hLe ih => exact ⟨.typeLift ih.1 hBound hLe, .typeLift ih.2 hBound hLe⟩
  case piTypeCongr _ hA hB _ _ _ _ _ _ _ | sigmaCongr _ hA hB _ _ _ _ _ _ _ =>
    exact ⟨hA, hB⟩
  case familyTypeCongr _ hB _ _ hsa hsb _ _ ihEq =>
    exact ⟨hB.substTerm (CheckedTermSubst.single ihEq.1 hsa),
      hB.substTerm (CheckedTermSubst.single ihEq.2 hsb)⟩
  case shapeCongr hA hB _ _ _ _ => exact ⟨hA, hB⟩
  case idCongr hA hB _ _ _ _ _ _ _ _ _ _ => exact ⟨hA, hB⟩
  case reflCongr hl hr _ _ _ _ => exact ⟨hl, hr⟩
  case idElimCongr hl hr _ _ _ _ _ _ _ _ => exact ⟨hl, hr⟩
  case restrictCongr hA hB _ _ _ _ _ _ _ _ _ _ => exact ⟨hA, hB⟩
  case lamCongr hA hB _ _ _ ih => exact ⟨.piLam hA hB ih.1, .piLam hA hB ih.2⟩
  case pairCongr hp hq _ _ _ _ _ _ => exact ⟨hp, hq⟩
  case fstCongr _ ih => exact ⟨.sigmaFst ih.1, .sigmaFst ih.2⟩
  case sndCongr _ fibers same ih _ =>
    refine ⟨.sigmaSnd ih.1, ?_⟩
    have right := Derivable.sigmaSnd ih.2
    rcases same with eq | allowed
    · rw [eq] at right
      exact right
    · exact .transport right fibers allowed
  case appCongrAt _ _ fibers same ihf iha _ =>
    refine ⟨.piApp ihf.1 iha.1, ?_⟩
    have right := Derivable.piApp ihf.2 iha.2
    rcases same with eq | allowed
    · rw [eq] at right
      exact right
    · exact .transport right fibers allowed
  case appCongr _ ha ihEq _ => exact ⟨.piApp ihEq.1 ha, .piApp ihEq.2 ha⟩
  case sigmaEta hA hB hp _ _ _ => exact ⟨.sigmaPair hA hB (.sigmaFst hp) (.sigmaSnd hp), hp⟩
  case piEta _ _ hf hg _ _ _ _ _ _ => exact ⟨hf, hg⟩
  case shapeEta _ hf hg _ _ _ _ _ => exact ⟨hf, hg⟩
  case shapeAppCongr sorted _ onGuard e =>
    exact ⟨.shapeApp sorted e.1 onGuard, .shapeApp sorted e.2 onGuard⟩
  case shapeAppCongrAt left right level _ fn onLeft onRight _ mode convert _ _ =>
    refine ⟨.shapeApp left fn onLeft, ?_⟩
    have hr := Derivable.shapeApp right fn onRight
    cases level with
    | none => exact mode ▸ hr
    | some l => exact .transport hr (convert l rfl) mode
  case forgetCongr hA hR _ _ _ e =>
    exact ⟨.coerceApp (.restrictForget hR) hA e.1, .coerceApp (.restrictForget hR) hA e.2⟩
  case forgetIntro hA hR ht hu _ _ _ _ =>
    exact ⟨.coerceApp (.restrictForget hR) hA ht, hu⟩
  case restrictExt _ _ ht hu _ _ _ _ _ _ => exact ⟨ht, hu⟩
  case castCongr hType _ ihType ihTerms =>
    exact ⟨.coerceApp (.subConv hType) ihType.2 ihTerms.1,
      .coerceApp (.subConv hType) ihType.2 ihTerms.2⟩
  case termCover ha hb _ _ _ _ _ _ _ => exact ⟨ha, hb⟩
  all_goals trivial

/-- Both endpoints of type equality are formed at the stated classifier. -/
theorem Derivable.typeEqFormed {limits : UniverseLimits} {Γ : Context} {A B : Expr} {l : Level}
    (h : Derivable limits (.typeEq Γ A B l)) :
    Derivable limits (.isType Γ A l) ∧ Derivable limits (.isType Γ B l) :=
  h.equalityFormation

/-- Both terms have the common checked type, including a classifier at the top level. -/
theorem Derivable.termEqTyped {limits : UniverseLimits} {Γ : Context} {a b A : Expr}
    (h : Derivable limits (.termEq Γ a b A)) :
    Derivable limits (.hasType Γ a A) ∧ Derivable limits (.hasType Γ b A) :=
  h.equalityFormation

theorem Derivable.typeEqRefl {limits : UniverseLimits} {Γ : Context} {A : Expr} {l : Level}
    (hA : Derivable limits (.isType Γ A l)) (hs : A.checkScope Γ.cubes Γ.types.length = true) :
    Derivable limits (.typeEq Γ A A l) :=
  .typeEqStep hA hA (.typeRefl hA hs)

theorem Derivable.termEqRefl {limits : UniverseLimits} {Γ : Context} {a A : Expr}
    (ha : Derivable limits (.hasType Γ a A)) :
    Derivable limits (.termEq Γ a a A) :=
  .termEqStep ha ha (.termRefl ha)

/-- The raw witness for converting a typed term along a certified equality. -/
def Expr.cast (t A B : Expr) : Expr := .coerce (.lam A (.var 0)) B t

theorem Derivable.cast {limits : UniverseLimits} {Γ : Context} {t A B : Expr} {l : Level}
    (ht : Derivable limits (.hasType Γ t A)) (equal : Derivable limits (.typeEq Γ A B l)) :
    Derivable limits (.hasType Γ (t.cast A B) B) :=
  .coerceApp (.subConv equal) equal.typeEqFormed.2 ht

/-- Replace the newest variable. Older variables keep their indices. -/
def TermSubst.replaceNewest (t : Expr) : TermSubst
  | 0 => t
  | i + 1 => .var (i + 1)

private theorem Expr.renameTerm_replaceNewest (e : Expr) (Ξ : CubeCtx) (t : Expr) (i : Nat) :
    (e.renameTerm (fun j => j + (i + 1))).substTerm Ξ (TermSubst.replaceNewest t) =
      e.renameTerm (fun j => j + (i + 1)) := by
  rw [Expr.substTerm_renameTerm, ← Expr.substTerm_id (e.renameTerm (fun j => j + (i + 1))) Ξ,
    Expr.substTerm_renameTerm]
  rfl

/-- An invariant equality of the newest annotations gives a substitution
into the original telescope. The transported variable carries its cast. -/
theorem CheckedTermSubst.convertNewest {limits : UniverseLimits} {Γ : Context} {A B : Expr} {l : Level}
    (h : Derivable limits (.typeEq Γ A B l)) :
    CheckedTermSubst limits (Γ.withTerm A) (Γ.withTerm B).types
      (TermSubst.replaceNewest ((.var 0 : Expr).cast (B.renameTerm Nat.succ) (A.renameTerm Nat.succ))) := by
  let t := (.var 0 : Expr).cast (B.renameTerm Nat.succ) (A.renameTerm Nat.succ)
  have formedB := h.typeEqFormed.2
  have scopeB := h.typeEqScope.2
  have target : CheckedContext limits (Γ.withTerm B) := .extendContext h.checkedContext formedB scopeB
  refine ⟨target, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      have shifted : ∀ {C : Expr}, C.checkScope Γ.cubes Γ.types.length = true →
          (C.renameTerm Nat.succ).checkScope Γ.cubes (Γ.types.length + 1) = true :=
        Expr.checkScope_renameTerm (fun {_} hi => Nat.succ_lt_succ hi)
      have wa := shifted h.typeEqScope.1
      have wb := shifted scopeB
      simp [TermSubst.replaceNewest, Expr.cast, Expr.checkScope, Context.withTerm, wa, wb]
    | succ i => exact decide_eq_true hi
  · intro i T hi
    change Derivable limits (.hasType (Γ.withTerm B) ((TermSubst.replaceNewest t) i)
      ((T.renameTerm (fun j => j + (i + 1))).substTerm Γ.cubes (TermSubst.replaceNewest t)))
    rw [Expr.renameTerm_replaceNewest]
    cases i with
    | zero =>
      change some (Modality.id, A) = some (Modality.id, T) at hi
      cases hi
      have under := h.weakenTerm formedB scopeB
      change Derivable limits (.typeEq (Γ.withTerm B)
        (A.substTerm Γ.cubes (fun i => .var (i + 1)))
        (B.substTerm Γ.cubes (fun i => .var (i + 1))) l) at under
      simp only [← Expr.substTerm_renameTerm, Expr.substTerm_id] at under
      exact (Derivable.var (A := B) target rfl).cast under.typeSymm
    | succ i => exact .var target hi

/-- Change the newest annotation of a checked context by substituting a
cast of its variable. The existing substitution action lifts under later binders. -/
theorem Derivable.convertNewest {limits : UniverseLimits} {j : Judgment} {Γ : Context}
    {A B : Expr} {l : Level} (derivation : Derivable limits j) (context : j.context = Γ.withTerm A)
    (h : Derivable limits (.typeEq Γ A B l)) :
    Derivable limits (j.substTerm (Γ.withTerm B).types
      (TermSubst.replaceNewest ((.var 0 : Expr).cast (B.renameTerm Nat.succ) (A.renameTerm Nat.succ)))) :=
  derivation.substTerm (context.symm ▸ CheckedTermSubst.convertNewest h)

/-- Reverse the ordering of a checked two-face cover by using the same
typed overlap equality in the opposite direction. -/
theorem Derivable.recOrSwap {limits : UniverseLimits} {Γ : Context} {A a b : Expr}
    {φ ψ : Tope} {l : Level}
    (hA : Derivable limits (.isType Γ A l))
    (ha : Derivable limits (.hasType (Γ.withFace φ) a A))
    (hb : Derivable limits (.hasType (Γ.withFace ψ) b A))
    (overlap : Derivable limits (.termEq ((Γ.withFace φ).withFace ψ) a b A))
    (cover : TopeEntails Γ.cubes Γ.topes (.disj φ ψ)) :
    Derivable limits (.termEq Γ (.recOr φ a ψ b) (.recOr ψ b φ a) A) := by
  have hφ := ha.checkedContext.faceScope
  have hψ := hb.checkedContext.faceScope
  have revOverlap : Derivable limits (.termEq ((Γ.withFace ψ).withFace φ) b a A) := by
    apply Derivable.termSymm
    apply overlap.refineTopes (Ψ := φ :: ψ :: Γ.topes)
    · change (φ :: ψ :: Γ.topes).all (Tope.checkScope Γ.cubes) = true
      simpa only [List.all_cons, Bool.and_eq_true] using ⟨hφ, hψ, hA.checkedContext.topeScope⟩
    · intro θ hm
      change θ ∈ ψ :: φ :: Γ.topes at hm
      exact .assume (by simpa only [List.mem_cons, or_left_comm] using hm)
  have revCover : TopeEntails Γ.cubes Γ.topes (.disj ψ φ) :=
    .disjElim cover (.disjIntroR (.assume (List.mem_cons_self ..)))
      (.disjIntroL (.assume (List.mem_cons_self ..)))
  have original := Derivable.recOrEq hA ha hb overlap cover
  have reversed := Derivable.recOrEq hA hb ha revOverlap revCover
  apply Derivable.termCover original reversed (φ := φ) (ψ := ψ) _ _ cover
  · have assumed : TopeEntails Γ.cubes (Γ.withFace φ).topes φ := .assume (List.mem_cons_self ..)
    have old := original.assumeFace hφ
    have new := reversed.assumeFace hφ
    exact .termTrans (.termEqStep old ha
      (.recOrBetaLeft old (ha.assumeFace hφ) assumed))
      (.termSymm (.termEqStep new ha (.recOrBetaRight new (ha.assumeFace hφ) assumed)))
  · have assumed : TopeEntails Γ.cubes (Γ.withFace ψ).topes ψ := .assume (List.mem_cons_self ..)
    have old := original.assumeFace hψ
    have new := reversed.assumeFace hψ
    exact .termTrans (.termEqStep old hb
      (.recOrBetaRight old (hb.assumeFace hψ) assumed))
      (.termSymm (.termEqStep new hb (.recOrBetaLeft new (hb.assumeFace hψ) assumed)))

end RzkCore
