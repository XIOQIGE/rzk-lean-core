import RzkCore.Instantiation

/-!
# Shape function typing

Reindexing a shape judgment substitutes the cube variables, reindexes the
ordinary telescope and allows stronger tope assumptions. The shape β rule
uses a sorted argument and the instantiated guard. The resulting term and
its type can be checked by the same reindexing theorem.
-/

namespace RzkCore

/-- Weakening a tope context preserves entailment. -/
theorem TopeEntails.weaken {Ξ : CubeCtx} {Φ Ψ : TopeCtx} {φ : Tope}
    (h : TopeEntails Ξ Φ φ) (inc : ∀ ψ ∈ Φ, ψ ∈ Ψ) : TopeEntails Ξ Ψ φ := by
  induction h generalizing Ψ with
  | assume hm => exact .assume (inc _ hm)
  | topIntro => exact .topIntro
  | botElim _ ih => exact .botElim (ih inc)
  | conjIntro _ _ ih₁ ih₂ => exact .conjIntro (ih₁ inc) (ih₂ inc)
  | conjElimL _ ih => exact .conjElimL (ih inc)
  | conjElimR _ ih => exact .conjElimR (ih inc)
  | disjIntroL _ ih => exact .disjIntroL (ih inc)
  | disjIntroR _ ih => exact .disjIntroR (ih inc)
  | disjElim _ _ _ ih ih₁ ih₂ =>
      exact .disjElim (ih inc)
        (ih₁ fun _ hm => (List.mem_cons.mp hm).elim (by simp_all) (fun h => List.mem_cons_of_mem _ (inc _ h)))
        (ih₂ fun _ hm => (List.mem_cons.mp hm).elim (by simp_all) (fun h => List.mem_cons_of_mem _ (inc _ h)))
  | eqRefl => exact .eqRefl
  | leRefl => exact .leRefl
  | leZero hs => exact .leZero hs
  | leOne hs => exact .leOne hs
  | zeroNeOne _ ih => exact .zeroNeOne (ih inc)
  | leTrans _ _ ih₁ ih₂ => exact .leTrans (ih₁ inc) (ih₂ inc)
  | leAntisym _ _ ih₁ ih₂ => exact .leAntisym (ih₁ inc) (ih₂ inc)
  | leTotal hr hs => exact .leTotal hr hs
  | eqSymm _ ih => exact .eqSymm (ih inc)
  | eqTrans _ _ ih₁ ih₂ => exact .eqTrans (ih₁ inc) (ih₂ inc)
  | leCongr _ _ _ ih₁ ih₂ ih₃ => exact .leCongr (ih₁ inc) (ih₂ inc) (ih₃ inc)
  | eqPair _ _ ih₁ ih₂ => exact .eqPair (ih₁ inc) (ih₂ inc)
  | eqFst _ ih => exact .eqFst (ih inc)
  | eqSnd _ ih => exact .eqSnd (ih inc)
  | unitUnique hr hs => exact .unitUnique hr hs
  | fstBeta hr hs => exact .fstBeta hr hs
  | sndBeta hr hs => exact .sndBeta hr hs
  | prodEta hp => exact .prodEta hp

private theorem refine_cons {Ξ : CubeCtx} {Φ Ψ : TopeCtx} {branch : Tope}
    (h : ∀ φ ∈ Φ, TopeEntails Ξ Ψ φ) :
    ∀ φ ∈ branch :: Φ, TopeEntails Ξ (branch :: Ψ) φ := by
  intro φ hm
  rcases List.mem_cons.mp hm with rfl | hmem
  · exact .assume (by simp)
  · exact (h φ hmem).weaken (fun _ hmem => List.mem_cons_of_mem _ hmem)

/-- Cut: a stronger context may discharge source assumptions by entailment. -/
theorem TopeEntails.refine {Ξ : CubeCtx} {Φ Ψ : TopeCtx} {φ : Tope}
    (h : TopeEntails Ξ Φ φ) (entails : ∀ ψ ∈ Φ, TopeEntails Ξ Ψ ψ) :
    TopeEntails Ξ Ψ φ := by
  induction h generalizing Ψ with
  | assume hm => exact entails _ hm
  | topIntro => exact .topIntro
  | botElim _ ih => exact .botElim (ih entails)
  | conjIntro _ _ ih₁ ih₂ => exact .conjIntro (ih₁ entails) (ih₂ entails)
  | conjElimL _ ih => exact .conjElimL (ih entails)
  | conjElimR _ ih => exact .conjElimR (ih entails)
  | disjIntroL _ ih => exact .disjIntroL (ih entails)
  | disjIntroR _ ih => exact .disjIntroR (ih entails)
  | disjElim _ _ _ ih ih₁ ih₂ =>
      exact .disjElim (ih entails) (ih₁ (refine_cons entails)) (ih₂ (refine_cons entails))
  | eqRefl => exact .eqRefl
  | leRefl => exact .leRefl
  | leZero hs => exact .leZero hs
  | leOne hs => exact .leOne hs
  | zeroNeOne _ ih => exact .zeroNeOne (ih entails)
  | leTrans _ _ ih₁ ih₂ => exact .leTrans (ih₁ entails) (ih₂ entails)
  | leAntisym _ _ ih₁ ih₂ => exact .leAntisym (ih₁ entails) (ih₂ entails)
  | leTotal hr hs => exact .leTotal hr hs
  | eqSymm _ ih => exact .eqSymm (ih entails)
  | eqTrans _ _ ih₁ ih₂ => exact .eqTrans (ih₁ entails) (ih₂ entails)
  | leCongr _ _ _ ih₁ ih₂ ih₃ => exact .leCongr (ih₁ entails) (ih₂ entails) (ih₃ entails)
  | eqPair _ _ ih₁ ih₂ => exact .eqPair (ih₁ entails) (ih₂ entails)
  | eqFst _ ih => exact .eqFst (ih entails)
  | eqSnd _ ih => exact .eqSnd (ih entails)
  | unitUnique hr hs => exact .unitUnique hr hs
  | fstBeta hr hs => exact .fstBeta hr hs
  | sndBeta hr hs => exact .sndBeta hr hs
  | prodEta hp => exact .prodEta hp

private theorem Context.substCube_comp {Ξ' Ξ'' : CubeCtx} (ctx : Context)
    (σ : CubeSubst Ξ' ctx.cubes) (τ : CubeSubst Ξ'' Ξ') :
    (ctx.substCube σ).substCube τ = ctx.substCube (τ.comp σ) := by
  cases ctx
  simp [Context.substCube, TopeCtx.subst_comp, List.map_map, Function.comp_def, Expr.substCube_comp]

private theorem Context.substCube_id (ctx : Context) :
    ctx.substCube (CubeSubst.id ctx.cubes) = ctx := by
  cases ctx
  simp [Context.substCube, TopeCtx.subst_id, Expr.substCube_id]

private theorem PrincipalLevel.substCube {Ξ' Ξ : CubeCtx} {Γ : TyCtx}
    (σ : CubeSubst Ξ' Ξ) {A : Expr} {l : Level} (h : PrincipalLevel Γ A l) :
    PrincipalLevel (Γ.map fun (m, T) => (m, T.substCube σ)) (A.substCube σ) l := by
  cases h with
  | univ => exact .univ _
  | var hget =>
      exact .var (by simp [List.getElem?_map, hget, Expr.substCube])

private theorem UniverseType.substCube {Ξ' Ξ : CubeCtx} {Γ : TyCtx}
    (σ : CubeSubst Ξ' Ξ) {limits : UniverseLimits} {A : Expr} {l : Level}
    (h : UniverseType limits Γ A l) :
    UniverseType limits (Γ.map fun (m, T) => (m, T.substCube σ)) (A.substCube σ) l := by
  obtain ⟨k, hk, hp, hl, hle⟩ := h
  exact ⟨k, hk.substCube σ, hp, hl, hle⟩

private theorem CheckedTelescope.substCube {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {limits : UniverseLimits} {Γ : TyCtx} (h : CheckedTelescope limits Γ) :
    CheckedTelescope limits (Γ.map fun (m, T) => (m, T.substCube σ)) := by
  induction h with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih (hA.substCube σ)

/-- A scoped substitution with a checked target tope context. Each source
assumption follows after reindexing. The ordinary telescope is reindexed along
the same substitution. -/
structure ShapeContextMap (target source : Context) where
  cubes : CubeSubst target.cubes source.cubes
  types : target.types = (source.substCube cubes).types
  sorted : target.topes.all (Tope.checkScope target.cubes) = true
  entails : ∀ φ ∈ source.topes, TopeEntails target.cubes target.topes (φ.subst cubes)

private def ShapeContextMap.withTerm {Δ Γ : Context} (map : ShapeContextMap Δ Γ) (A : Expr) :
    ShapeContextMap (Δ.withTerm (A.substCube map.cubes)) (Γ.withTerm A) where
  cubes := map.cubes
  types := by simp [Context.withTerm, Context.substCube, map.types]
  sorted := map.sorted
  entails := map.entails

private theorem Expr.pathBinder_substCube {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) (A a : Expr) :
    (A.pathBinder a).substCube σ = (A.substCube σ).pathBinder (a.substCube σ) := by
  simp only [Expr.pathBinder, Expr.substCube, Expr.renameTerm_substCube]

private def ShapeContextMap.withPath {Δ Γ : Context} (map : ShapeContextMap Δ Γ) (A a : Expr) :
    ShapeContextMap (Δ.withPath (A.substCube map.cubes) (a.substCube map.cubes)) (Γ.withPath A a) where
  cubes := map.cubes
  types := by simp [Context.withPath, Context.withTerm, Context.substCube, map.types, Expr.pathBinder_substCube]
  sorted := map.sorted
  entails := map.entails

private def ShapeContextMap.withFace {Δ Γ : Context} (map : ShapeContextMap Δ Γ) (φ : Tope)
    (hs : φ.checkScope Γ.cubes = true) :
    ShapeContextMap (Δ.withFace (φ.subst map.cubes)) (Γ.withFace φ) where
  cubes := map.cubes
  types := map.types
  sorted := by simpa [Context.withFace, map.sorted] using φ.checkScope_subst map.cubes hs
  entails ψ hm := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .assume (List.mem_cons_self ..)
    · exact (map.entails ψ hm).weaken (fun _ h => List.mem_cons_of_mem _ h)

theorem ShapeContextMap.mapEntails {Δ Γ : Context} (map : ShapeContextMap Δ Γ)
    {φ : Tope} (h : TopeEntails Γ.cubes Γ.topes φ) :
    TopeEntails Δ.cubes Δ.topes (φ.subst map.cubes) := by
  apply (h.subst map.cubes).refine
  intro θ hm
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
  exact map.entails ψ hψ

def ShapeContextMap.withGuard {Δ Γ : Context} (map : ShapeContextMap Δ Γ) (J : Cube)
    (φ : Tope) (hφ : φ.checkScope (J :: Γ.cubes) = true) :
    ShapeContextMap (Δ.withCubeGuard J (φ.subst (map.cubes.lift J))) (Γ.withCubeGuard J φ) where
  cubes := map.cubes.lift J
  types := by
    change (Δ.substCube (CubeSubst.weaken J Δ.cubes)).types =
      ((Γ.substCube (CubeSubst.weaken J Γ.cubes)).substCube (map.cubes.lift J)).types
    rw [Context.substCube_comp, CubeSubst.lift_weaken, ← Context.substCube_comp]
    simp only [Context.substCube, map.types]
  sorted := by
    simp only [Context.withCubeGuard, Context.substCube, List.all_cons, Bool.and_eq_true,
      TopeCtx.subst, List.all_eq_true]
    refine ⟨φ.checkScope_subst (map.cubes.lift J) hφ, ?_⟩
    intro θ hm
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
    exact ψ.checkScope_subst _ (List.all_eq_true.mp map.sorted ψ hψ)
  entails := by
    intro θ hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .assume (List.mem_cons.mpr (Or.inl rfl))
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
      have proof := (map.entails ψ hψ).subst (CubeSubst.weaken J Δ.cubes)
      have raised := proof.weaken (Ψ := (Δ.withCubeGuard J (φ.subst (map.cubes.lift J))).topes)
        (fun _ hm => List.mem_cons_of_mem _ hm)
      rw [← Tope.subst_comp, ← CubeSubst.lift_weaken, Tope.subst_comp] at raised
      exact raised

/-- Every derivation in the current fragment has a checked local context. -/
theorem Derivable.checkedContext {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) : CheckedContext limits j.context := by
  induction h
  case boundedContext hφ hΓ => exact .boundedContext hφ hΓ
  case extendContext hctx hA hs _ _ => exact .extendContext hctx hA hs
  case shapeAppCongrAt _ _ _ _ _ _ _ _ _ _ ihf _ => exact ihf
  all_goals assumption

/-- A guard in a checked shape context is scoped over the extended cube. -/
theorem CheckedContext.guardScope {limits : UniverseLimits} {ctx : Context}
    {J : Cube} {φ : Tope} (h : CheckedContext limits (ctx.withCubeGuard J φ)) :
    φ.checkScope (J :: ctx.cubes) = true := by
  have sorted := h.topeScope
  simp only [Context.withCubeGuard, Context.substCube, List.all_cons, Bool.and_eq_true] at sorted
  exact sorted.1

/-- The guard in a well-formed family is scoped over the extended cube. -/
theorem Derivable.guardScope {limits : UniverseLimits} {ctx : Context}
    {J : Cube} {φ : Tope} {A : Expr} {l : Level}
    (h : Derivable limits (.isType (ctx.withCubeGuard J φ) A l)) :
    φ.checkScope (J :: ctx.cubes) = true :=
  h.checkedContext.guardScope

/-- A face in a checked context extension is sorted in the original cube. -/
theorem CheckedContext.faceScope {limits : UniverseLimits} {ctx : Context} {φ : Tope}
    (h : CheckedContext limits (ctx.withFace φ)) : φ.checkScope ctx.cubes = true := by
  have sorted := h.topeScope
  simp only [Context.withFace, List.all_cons, Bool.and_eq_true] at sorted
  exact sorted.1

private theorem ShapeContextMap.mapType {Δ Γ : Context} (map : ShapeContextMap Δ Γ)
    {limits : UniverseLimits} {A : Expr} {l : Level} (h : UniverseType limits Γ.types A l) :
    UniverseType limits Δ.types (A.substCube map.cubes) l := by
  rw [map.types]
  exact h.substCube map.cubes

private theorem ShapeContextMap.mapExprScope {Δ Γ : Context} (map : ShapeContextMap Δ Γ)
    {e : Expr} (hs : e.checkScope Γ.cubes Γ.types.length = true) :
    (e.substCube map.cubes).checkScope Δ.cubes Δ.types.length = true := by
  have hLength : Δ.types.length = Γ.types.length := by
    simpa only [Context.substCube, List.length_map] using congrArg List.length map.types
  rw [hLength]
  exact Expr.checkScope_substCube map.cubes hs

private theorem Expr.substCube_inst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {J : Cube} {arg : CubeTerm} (sorted : CubeTyping Ξ arg J) (A : Expr) :
    (A.substCube (CubeSubst.single sorted)).substCube σ =
      (A.substCube (σ.lift J)).substCube (CubeSubst.single (sorted.subst σ)) := by
  rw [← Expr.substCube_comp, CubeSubst.comp_single, Expr.substCube_comp]

private theorem Tope.subst_inst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {J : Cube} {arg : CubeTerm} (sorted : CubeTyping Ξ arg J) (φ : Tope) :
    (φ.subst (CubeSubst.single sorted)).subst σ =
      (φ.subst (σ.lift J)).subst (CubeSubst.single (sorted.subst σ)) := by
  rw [← Tope.subst_comp, CubeSubst.comp_single, Tope.subst_comp]

private theorem Expr.forPath_substCube {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ) (B y p : Expr) :
    (B.substTerm Ξ (TermSubst.forPath y p)).substCube σ =
      (B.substCube σ).substTerm Ξ' (TermSubst.forPath (y.substCube σ) (p.substCube σ)) := by
  rw [Expr.substTerm_substCube]
  congr
  funext i
  rcases i with _ | _ | i <;> rfl

private theorem Expr.substTerm_single_substCube {Ξ' Ξ : CubeCtx}
    (σ : CubeSubst Ξ' Ξ) (e arg : Expr) :
    (e.substTerm Ξ (TermSubst.single arg)).substCube σ =
      (e.substCube σ).substTerm Ξ' (TermSubst.single (arg.substCube σ)) := by
  rw [Expr.substTerm_substCube]
  congr
  funext i
  cases i <;> rfl

/-- Change the cube and tope context of a raw judgment and reindex its expressions. -/
def Judgment.reindexCube {Δ : Context} : (j : Judgment) → ShapeContextMap Δ j.context → Judgment
  | .isContext _, _ => .isContext Δ
  | .isType _ A l, k => .isType Δ (A.substCube k.cubes) l
  | .hasType _ t A, k => .hasType Δ (t.substCube k.cubes) (A.substCube k.cubes)
  | .convType _ A B, k => .convType Δ (A.substCube k.cubes) (B.substCube k.cubes)
  | .convTerm _ t u A, k => .convTerm Δ (t.substCube k.cubes) (u.substCube k.cubes) (A.substCube k.cubes)
  | .typeEq _ A B l, k => .typeEq Δ (A.substCube k.cubes) (B.substCube k.cubes) l
  | .termEq _ t u A, k => .termEq Δ (t.substCube k.cubes) (u.substCube k.cubes) (A.substCube k.cubes)
  | .subType _ A B c, k => .subType Δ (A.substCube k.cubes) (B.substCube k.cubes) (c.substCube k.cubes)

/-- Simultaneous cube substitution and refinement preserve derivability. -/
theorem Derivable.reindexCube {limits : UniverseLimits} {j : Judgment} (h : Derivable limits j)
    {Δ : Context} (map : ShapeContextMap Δ j.context) : Derivable limits (j.reindexCube map) := by
  induction h generalizing Δ with
  | boundedContext _ hΓ =>
      exact .boundedContext map.sorted (map.types.symm ▸ hΓ.substCube map.cubes)
  | @extendContext ctx A l _ _ hscope ihctx ihA =>
      change ShapeContextMap Δ (ctx.withTerm A) at map
      let older := { Δ with types := (ctx.substCube map.cubes).types }
      let old : ShapeContextMap older ctx := ⟨map.cubes, rfl, map.sorted, map.entails⟩
      have hΔ : older.withTerm (A.substCube map.cubes) = Δ := by
        cases Δ
        simpa only [older, Context.withTerm, Context.substCube, List.map_cons, Context.mk.injEq,
          true_and] using map.types.symm
      have hs := Expr.checkScope_substCube map.cubes hscope
      change Derivable limits (.isContext Δ)
      exact Eq.mp (congrArg (fun c => Derivable limits (.isContext c)) hΔ)
        (Derivable.extendContext (ihctx old) (ihA old)
          (by simpa only [older, Context.substCube, List.length_map] using hs))
  | typeForm _ hA ih => exact .typeForm (ih map) (map.mapType hA)
  | universeMember _ hA ih => exact .universeMember (ih map) (map.mapType hA)
  | typeLift _ hj hle ih => exact .typeLift (ih map) hj hle
  | typeOfMember _ hl ih => exact .typeOfMember (ih map) hl
  | memberOfType _ ih => exact .memberOfType (ih map)
  | memberLift _ hj hle ih => exact .memberLift (ih map) hj hle
  | @var ctx i A _ hget ih =>
      have hget' : Δ.types[i]? = some (.id, A.substCube map.cubes) := by
        rw [map.types]
        simp [Judgment.context, Context.substCube, List.getElem?_map, hget]
      simpa only [Judgment.reindexCube, Expr.substCube, Expr.renameTerm_substCube] using
        (Derivable.var (ih map) hget')
  | @piForm ctx A B l k _ _ hk ihA ihB =>
      exact .piForm (ihA map) (ihB (map.withTerm A)) hk
  | @piLam ctx A B body l k _ _ _ ihA ihB ihbody =>
      exact .piLam (ihA map) (ihB (map.withTerm A)) (ihbody (map.withTerm A))
  | @piApp ctx A B f arg _ _ ihf iharg =>
      change ShapeContextMap Δ ctx at map
      change Derivable limits (.hasType Δ (.app (f.substCube map.cubes) (arg.substCube map.cubes))
        ((B.substTerm ctx.cubes (TermSubst.single arg)).substCube map.cubes))
      exact (Expr.substTerm_single_substCube map.cubes B arg).symm ▸
        Derivable.piApp (ihf map) (iharg map)
  | typeRefl _ hscope ih => exact .typeRefl (ih map) (map.mapExprScope hscope)
  | termRefl _ ih => exact .termRefl (ih map)
  | @piCongr ctx A A' B B' l k i _ _ _ _ _ ihA ih ih' ihDom ihCod =>
      exact .piCongr (ihA map) (ih map) (ih' map) (ihDom map) (ihCod (map.withTerm A))
  | @piBeta ctx A B body arg l k _ _ _ _ hscope ihA ihB ihbody iharg =>
      change ShapeContextMap Δ ctx at map
      change Derivable limits (.convTerm Δ
        (.app (.lam (A.substCube map.cubes) (body.substCube map.cubes)) (arg.substCube map.cubes))
        ((body.substTerm ctx.cubes (TermSubst.single arg)).substCube map.cubes)
        ((B.substTerm ctx.cubes (TermSubst.single arg)).substCube map.cubes))
      have beta := Derivable.piBeta (ctx := Δ) (ihA map) (ihB (map.withTerm A))
        (ihbody (map.withTerm A)) (iharg map) (map.mapExprScope hscope)
      exact (Expr.substTerm_single_substCube map.cubes body arg).symm ▸
        (Expr.substTerm_single_substCube map.cubes B arg).symm ▸ beta
  | @sigmaForm ctx A B l k _ _ hk ihA ihB =>
      exact .sigmaForm (ihA map) (ihB (map.withTerm A)) hk
  | @sigmaPair ctx A B a b l k _ _ _ _ ihA ihB iha ihb =>
      change ShapeContextMap Δ ctx at map
      exact .sigmaPair (ihA map) (ihB (map.withTerm A)) (iha map)
        (Expr.substTerm_single_substCube map.cubes B a ▸ ihb map)
  | sigmaFst _ ih => exact .sigmaFst (ih map)
  | @sigmaSnd ctx A B p _ ih =>
      change ShapeContextMap Δ ctx at map
      simp only [Judgment.reindexCube]
      erw [Expr.substTerm_single_substCube map.cubes B (.fst p)]
      exact .sigmaSnd (ih map)
  | sigmaFstBeta _ _ ihp iha => exact .sigmaFstBeta (ihp map) (iha map)
  | @familyCongr ctx A B a b l k _ _ _ _ _ hsB hsa hsb ihA ihB iha ihb ihEq =>
      change ShapeContextMap Δ ctx at map
      let under := map.withTerm A
      have congruence := Derivable.familyCongr (ihA map) (ihB under) (iha map) (ihb map) (ihEq map)
        (under.mapExprScope hsB) (map.mapExprScope hsa) (map.mapExprScope hsb)
      simp only [Judgment.reindexCube]
      erw [Expr.substTerm_single_substCube map.cubes B a, Expr.substTerm_single_substCube map.cubes B b]
      exact congruence
  | @sigmaSndConvert ctx B a b k _ _ _ ihb ihType ihEq =>
      change ShapeContextMap Δ ctx at map
      have component := ihb map
      have formed := ihType map
      have fibers := ihEq map
      simp only [Judgment.reindexCube] at component formed fibers ⊢
      erw [Expr.substTerm_single_substCube map.cubes B a] at component fibers
      erw [Expr.substTerm_single_substCube map.cubes B (.fst (.pair a b))] at formed fibers ⊢
      exact .sigmaSndConvert component formed fibers
  | @sigmaSndBeta ctx A B a b _ _ ihp ihb =>
      change ShapeContextMap Δ ctx at map
      have component := ihb map
      simp only [Judgment.reindexCube] at component ⊢
      erw [Expr.substTerm_single_substCube map.cubes B (.fst (.pair a b))] at component ⊢
      exact .sigmaSndBeta (ihp map) component
  | @shapeForm ctx J φ A l _ hA ihctx ih =>
      exact .shapeForm (ihctx map) (ih (map.withGuard J φ hA.guardScope))
  | @shapeLam ctx J φ A body l _ hA hbody ihctx ihA ihbody =>
      let under := map.withGuard J φ hA.guardScope
      exact .shapeLam (ihctx map) (ihA under) (ihbody under)
  | @shapeApp ctx J φ A f arg sorted _ hφ ih =>
      change ShapeContextMap Δ ctx at map
      change Derivable limits (.hasType Δ
        (.shapeApp (f.substCube map.cubes) (arg.subst map.cubes))
        ((A.substCube (CubeSubst.single sorted)).substCube map.cubes))
      have reindexed := Derivable.shapeApp (sorted.subst map.cubes) (ih map)
        (Tope.subst_inst map.cubes sorted φ ▸ map.mapEntails hφ)
      exact (Expr.substCube_inst map.cubes sorted A).symm ▸ reindexed
  | @shapeBeta ctx J φ A body l arg sorted _ hA hbody hφ ihctx ihA ihbody =>
      change ShapeContextMap Δ ctx at map
      let under := map.withGuard J φ hA.guardScope
      change Derivable limits (.convTerm Δ
        (.shapeApp (.shapeLam J (φ.subst (map.cubes.lift J)) (body.substCube (map.cubes.lift J)))
          (arg.subst map.cubes))
        ((body.substCube (CubeSubst.single sorted)).substCube map.cubes)
        ((A.substCube (CubeSubst.single sorted)).substCube map.cubes))
      have reindexed := Derivable.shapeBeta (sorted.subst map.cubes) (ihctx map) (ihA under) (ihbody under)
        (Tope.subst_inst map.cubes sorted φ ▸ map.mapEntails hφ)
      exact (Expr.substCube_inst map.cubes sorted body).symm ▸
        (Expr.substCube_inst map.cubes sorted A).symm ▸ reindexed
  | subRefl _ ih => exact .subRefl (ih map)
  | restrictForget _ ih => exact .restrictForget (ih map)
  | restrictForm _ ha ihA iha =>
      exact .restrictForm (ihA map) (iha (map.withFace _ ha.checkedContext.faceScope))
  | restrictIntro _ _ hb ihR iht ihb =>
      exact .restrictIntro (ihR map) (iht map) (ihb (map.withFace _ hb.checkedContext.faceScope))
  | coerceApp _ _ _ ihc ihB iht => exact .coerceApp (ihc map) (ihB map) (iht map)
  | restrictBoundary _ ha _ hp ihA iha iht =>
      exact .restrictBoundary (ihA map) (iha (map.withFace _ ha.checkedContext.faceScope))
        (iht map) (map.mapEntails hp)
  | unitForm _ h ih => exact .unitForm (ih map) h
  | unitIntro _ h ih => exact .unitIntro (ih map) h
  | unitEta _ ih => exact .unitEta (ih map)
  | recBot _ h ih => exact .recBot (ih map) (map.mapEntails h)
  | termEqOfBot _ _ h iha ihb => exact .termEqOfBot (iha map) (ihb map) (map.mapEntails h)
  | recOr _ ha hb _ hcover ihA iha ihb ihEq =>
      let left := map.withFace _ ha.checkedContext.faceScope
      let right := map.withFace _ hb.checkedContext.faceScope
      exact .recOr (ihA map) (iha left) (ihb right)
        (ihEq (left.withFace _ hb.checkedContext.faceScope)) (map.mapEntails hcover)
  | recOrBetaLeft _ ha h ih iha =>
      exact .recOrBetaLeft (ih map) (iha (map.withFace _ ha.checkedContext.faceScope)) (map.mapEntails h)
  | recOrBetaRight _ hb h ih ihb =>
      exact .recOrBetaRight (ih map) (ihb (map.withFace _ hb.checkedContext.faceScope)) (map.mapEntails h)
  | idForm _ _ _ ihA iha ihy => exact .idForm (ihA map) (iha map) (ihy map)
  | idRefl _ _ ihA iha => exact .idRefl (ihA map) (iha map)
  | @idElim ctx A a B d y p l k _ _ _ _ _ _ _ ihA iha ihId ihB ihd ihy ihp =>
      change ShapeContextMap Δ ctx at map
      have hId := ihId (map.withTerm A)
      have hd := ihd map
      simp only [Judgment.reindexCube, Expr.pathBinder_substCube] at hId
      simp only [Judgment.reindexCube] at hd ⊢
      erw [Expr.forPath_substCube map.cubes B a (.refl a)] at hd
      erw [Expr.forPath_substCube map.cubes B y p]
      exact .idElim (ihA map) (iha map) hId (ihB (map.withPath A a)) hd (ihy map) (ihp map)
  | @idBeta ctx A a B d l k _ _ _ _ _ ihA iha ihId ihB ihd =>
      change ShapeContextMap Δ ctx at map
      have hId := ihId (map.withTerm A)
      have hd := ihd map
      simp only [Judgment.reindexCube, Expr.pathBinder_substCube] at hId
      simp only [Judgment.reindexCube] at hd ⊢
      erw [Expr.forPath_substCube map.cubes B a (.refl a)] at hd ⊢
      exact .idBeta (ihA map) (iha map) hId (ihB (map.withPath A a)) hd

  | typeEqStep _ _ _ ihA ihB ihEq => exact .typeEqStep (ihA map) (ihB map) (ihEq map)
  | termEqStep _ _ _ iha ihb ihEq => exact .termEqStep (iha map) (ihb map) (ihEq map)
  | typeSymm _ ih => exact .typeSymm (ih map)
  | typeTrans _ _ ihAB ihBC => exact .typeTrans (ihAB map) (ihBC map)
  | termSymm _ ih => exact .termSymm (ih map)
  | termTrans _ _ ihab ihbc => exact .termTrans (ihab map) (ihbc map)
  | codeCongr _ _ _ hsA hsB ihA ihB ihEq =>
      exact .codeCongr (ihA map) (ihB map) (ihEq map) (map.mapExprScope hsA) (map.mapExprScope hsB)
  | typeEqCodes _ ih => exact .typeEqCodes (ih map)
  | typeEqLift _ hBound hLe ih => exact .typeEqLift (ih map) hBound hLe
  | piTypeCongr _ _ _ _ _ ihA ihAB ihAB' ihDom ihCod =>
      exact .piTypeCongr (ihA map) (ihAB map) (ihAB' map) (ihDom map) (ihCod (map.withTerm _))
  | sigmaCongr _ _ _ _ _ ihA ihAB ihAB' ihDom ihCod =>
      exact .sigmaCongr (ihA map) (ihAB map) (ihAB' map) (ihDom map) (ihCod (map.withTerm _))
  | @familyTypeCongr ctx A B a b l k _ _ _ hsB hsa hsb ihA ihB ihEq =>
      change ShapeContextMap Δ ctx at map
      let under := map.withTerm A
      have congruence := Derivable.familyTypeCongr (ihA map) (ihB under) (ihEq map)
        (under.mapExprScope hsB) (map.mapExprScope hsa) (map.mapExprScope hsb)
      simp only [Judgment.reindexCube]
      erw [Expr.substTerm_single_substCube map.cubes B a, Expr.substTerm_single_substCube map.cubes B b]
      exact congruence
  | shapeCongr _ _ hEq ihA ihB ihEq =>
      exact .shapeCongr (ihA map) (ihB map) (ihEq (map.withGuard _ _ hEq.checkedContext.guardScope))
  | reflCongr _ _ _ hl hr e => exact .reflCongr (hl map) (hr map) (e map)
  | @idElimCongr ctx A a B d d' y y' p p' _ _ _ _ _ hl hr hd hy hp =>
      change ShapeContextMap Δ ctx at map
      have left := hl map
      have right := hr map
      have method := hd map
      simp only [Judgment.reindexCube] at left right method ⊢
      erw [Expr.forPath_substCube map.cubes B y p] at left right ⊢
      erw [Expr.forPath_substCube map.cubes B a (.refl a)] at method
      exact .idElimCongr left right method (hy map) (hp map)
  | idCongr _ _ _ _ _ hsA hsB ihA ihB ihType iha ihb =>
      exact .idCongr (ihA map) (ihB map) (ihType map) (iha map) (ihb map)
        (map.mapExprScope hsA) (map.mapExprScope hsB)
  | @restrictCongr ctx A B a b φ ψ l _ _ _ _ hForward hBack hsA hsB ihA ihB ihType ihEq =>
      have sortedLeft : φ.checkScope ctx.cubes = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsA).1).2
      have sortedRight : ψ.checkScope ctx.cubes = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsB).1).2
      let left := map.withFace φ sortedLeft
      let right := map.withFace ψ sortedRight
      exact .restrictCongr (ihA map) (ihB map) (ihType map) (ihEq (left.withFace ψ sortedRight))
        (left.mapEntails hForward) (right.mapEntails hBack)
        (map.mapExprScope hsA) (map.mapExprScope hsB)
  | @lamCongr ctx A B a b l k _ _ _ ihA ihB ihEq =>
      let under := map.withTerm A
      exact .lamCongr (ihA map) (ihB under) (ihEq under)
  | @pairCongr ctx A B a a' b b' _ _ _ _ ihp ihq iha ihb =>
      change ShapeContextMap Δ ctx at map
      have seconds := ihb map
      simp only [Judgment.reindexCube] at seconds
      erw [Expr.substTerm_single_substCube map.cubes B a] at seconds
      exact .pairCongr (ihp map) (ihq map) (iha map) seconds
  | fstCongr _ ih => exact .fstCongr (ih map)
  | @sndCongr ctx A B p q l _ _ same ih ihe =>
      change ShapeContextMap Δ ctx at map
      have e := ihe map
      have stable := same.imp (congrArg (fun C => C.substCube map.cubes))
        (fun h => Expr.transportTarget_substCube h map.cubes)
      simp only [Judgment.reindexCube] at e ⊢
      erw [Expr.substTerm_single_substCube map.cubes B (.fst p)] at e stable ⊢
      erw [Expr.substTerm_single_substCube map.cubes B (.fst q)] at e stable
      exact .sndCongr (ih map) e stable
  | @appCongrAt ctx A B f g a b l _ _ _ same ihf iha ihe =>
      change ShapeContextMap Δ ctx at map
      have e := ihe map
      have stable := same.imp (congrArg (fun C => C.substCube map.cubes))
        (fun h => Expr.transportTarget_substCube h map.cubes)
      simp only [Judgment.reindexCube] at e ⊢
      erw [Expr.substTerm_single_substCube map.cubes B a] at e stable ⊢
      erw [Expr.substTerm_single_substCube map.cubes B b] at e stable
      exact .appCongrAt (ihf map) (iha map) e stable
  | @appCongr ctx A B f g a _ _ ihEq iha =>
      change ShapeContextMap Δ ctx at map
      simp only [Judgment.reindexCube]
      erw [Expr.substTerm_single_substCube map.cubes B a]
      exact .appCongr (ihEq map) (iha map)
  | @sigmaEta ctx A B p l k _ _ _ ihA ihB ihp =>
      change ShapeContextMap Δ ctx at map
      exact .sigmaEta (ihA map) (ihB (map.withTerm A)) (ihp map)
  | @piEta ctx A B f g l k _ _ _ _ _ ihA ihB ihf ihg ihEq =>
      change ShapeContextMap Δ ctx at map
      let under := map.withTerm A
      apply Derivable.piEta (ihA map) (ihB under) (ihf map) (ihg map)
      have e := ihEq under
      simp only [Judgment.reindexCube, under, ShapeContextMap.withTerm] at e
      erw [Expr.atTermVar_substCube f map.cubes, Expr.atTermVar_substCube g map.cubes] at e
      exact e
  | @shapeEta ctx J φ A f g l hA _ _ _ ihA ihf ihg ihEq =>
      change ShapeContextMap Δ ctx at map
      let under := map.withGuard J φ hA.guardScope
      apply Derivable.shapeEta (ihA under) (ihf map) (ihg map)
      have e := ihEq under
      simp only [Judgment.reindexCube, under, ShapeContextMap.withGuard] at e
      erw [Expr.atCubeVar_substCube f J map.cubes, Expr.atCubeVar_substCube g J map.cubes] at e
      exact e
  | @shapeAppCongr ctx J φ A f g arg sorted _ hφ ih =>
      change ShapeContextMap Δ ctx at map
      change Derivable limits (.termEq Δ
        (.shapeApp (f.substCube map.cubes) (arg.subst map.cubes))
        (.shapeApp (g.substCube map.cubes) (arg.subst map.cubes))
        ((A.substCube (CubeSubst.single sorted)).substCube map.cubes))
      have reindexed := Derivable.shapeAppCongr (sorted.subst map.cubes) (ih map)
        (Tope.subst_inst map.cubes sorted φ ▸ map.mapEntails hφ)
      exact (Expr.substCube_inst map.cubes sorted A).symm ▸ reindexed
  | @shapeAppCongrAt ctx J φ A f r t left right level hscope _ hleft hright heq same _ ihf ihEq =>
      change ShapeContextMap Δ ctx at map
      change Derivable limits (.termEq Δ
        (.shapeApp (f.substCube map.cubes) (r.subst map.cubes))
        (.shapeApp (f.substCube map.cubes) (t.subst map.cubes))
        ((A.substCube (CubeSubst.single left)).substCube map.cubes))
      rw [Expr.substCube_inst map.cubes left A]
      refine Derivable.shapeAppCongrAt (left.subst map.cubes) (right.subst map.cubes) level
        (φ.checkScope_subst (map.cubes.lift J) hscope) (ihf map)
        (Tope.subst_inst map.cubes left φ ▸ map.mapEntails hleft)
        (Tope.subst_inst map.cubes right φ ▸ map.mapEntails hright)
        (map.mapEntails heq) ?_ ?_
      · cases level with
        | none =>
            simpa only [Expr.substCube_inst map.cubes left A, Expr.substCube_inst map.cubes right A]
              using congrArg (fun C => C.substCube map.cubes) same
        | some l =>
            simpa only [Expr.substCube_inst map.cubes left A]
              using Expr.transportTarget_substCube same map.cubes
      · intro l hl
        have fibers := ihEq l hl map
        change Derivable limits (.typeEq Δ
          ((A.substCube (CubeSubst.single right)).substCube map.cubes)
          ((A.substCube (CubeSubst.single left)).substCube map.cubes) l) at fibers
        rw [Expr.substCube_inst map.cubes right A, Expr.substCube_inst map.cubes left A] at fibers
        exact fibers
  | forgetCongr _ _ _ ihA ihR e => exact .forgetCongr (ihA map) (ihR map) (e map)
  | forgetIntro _ _ _ _ ihA ihR iht ihu => exact .forgetIntro (ihA map) (ihR map) (iht map) (ihu map)
  | restrictExt _ _ _ _ _ ihA ihR iht ihu e =>
      exact .restrictExt (ihA map) (ihR map) (iht map) (ihu map) (e map)
  | castCongr _ _ ihType ihTerm => exact .castCongr (ihType map) (ihTerm map)
  | termCover _ _ hLeft hRight hcover iha ihb ihLeft ihRight =>
      exact .termCover (iha map) (ihb map)
        (ihLeft (map.withFace _ hLeft.checkedContext.faceScope))
        (ihRight (map.withFace _ hRight.checkedContext.faceScope)) (map.mapEntails hcover)
  | subConv _ ih => exact .subConv (ih map)
  | transport _ _ h ih e =>
      exact .transport (ih map) (e map) (Expr.transportTarget_substCube h _)
  | restrictIntroEq _ _ hb ihR iht ihb =>
      exact .restrictIntroEq (ihR map) (iht map) (ihb (map.withFace _ hb.checkedContext.faceScope))
  | recOrEq _ ha hb _ hcover ihA iha ihb ihEq =>
      let left := map.withFace _ ha.checkedContext.faceScope
      let right := map.withFace _ hb.checkedContext.faceScope
      exact .recOrEq (ihA map) (iha left) (ihb right)
        (ihEq (left.withFace _ hb.checkedContext.faceScope)) (map.mapEntails hcover)

/-- A typed cube substitution reindexes the original tope context and telescope. -/
def ShapeContextMap.substitution {Γ : Context} {Ξ' : CubeCtx}
    (σ : CubeSubst Ξ' Γ.cubes) (h : Γ.topes.all (Tope.checkScope Γ.cubes) = true) :
    ShapeContextMap (Γ.substCube σ) Γ where
  cubes := σ
  types := rfl
  sorted := by
    simp only [Context.substCube, TopeCtx.subst, List.all_eq_true] at h ⊢
    intro φ hm
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
    exact ψ.checkScope_subst σ (h ψ hψ)
  entails _ hm := .assume (List.mem_map_of_mem hm)

/-- Cube substitution preserves any judgment in the current fragment. -/
theorem Derivable.substCube {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) {Ξ' : CubeCtx} (σ : CubeSubst Ξ' j.context.cubes) :
    Derivable limits (j.reindexCube (ShapeContextMap.substitution σ h.checkedContext.topeScope)) :=
  h.reindexCube _

/-- Refine only the tope assumptions, retaining the cube and ordinary contexts. -/
def ShapeContextMap.refinement {Γ : Context} (Ψ : TopeCtx)
    (sorted : Ψ.all (Tope.checkScope Γ.cubes) = true)
    (entails : ∀ φ ∈ Γ.topes, TopeEntails Γ.cubes Ψ φ) :
    ShapeContextMap { Γ with topes := Ψ } Γ where
  cubes := CubeSubst.id Γ.cubes
  types := by rw [Context.substCube_id]
  sorted := sorted
  entails φ hm := by simpa only [Tope.subst_id] using entails φ hm

/-- Replace the context of a judgment, leaving its raw expressions intact. -/
def Judgment.withContext (Δ : Context) : Judgment → Judgment
  | .isContext _ => .isContext Δ
  | .isType _ A l => .isType Δ A l
  | .hasType _ t A => .hasType Δ t A
  | .convType _ A B => .convType Δ A B
  | .convTerm _ t u A => .convTerm Δ t u A
  | .typeEq _ A B l => .typeEq Δ A B l
  | .termEq _ t u A => .termEq Δ t u A
  | .subType _ A B c => .subType Δ A B c

/-- Stronger tope assumptions preserve judgments, including under shape binders. -/
theorem Derivable.refineTopes {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) {Ψ : TopeCtx}
    (sorted : Ψ.all (Tope.checkScope j.context.cubes) = true)
    (entails : ∀ φ ∈ j.context.topes, TopeEntails j.context.cubes Ψ φ) :
    Derivable limits (j.withContext { j.context with topes := Ψ }) := by
  have hr := h.reindexCube (ShapeContextMap.refinement Ψ sorted entails)
  cases j <;>
    simpa only [Judgment.reindexCube, ShapeContextMap.refinement, Expr.substCube_id,
      Judgment.withContext] using hr

/-- Add a sorted face assumption to any judgment. -/
theorem Derivable.assumeFace {limits : UniverseLimits} {j : Judgment} {φ : Tope}
    (h : Derivable limits j) (hs : φ.checkScope j.context.cubes = true) :
    Derivable limits (j.withContext (j.context.withFace φ)) :=
  h.refineTopes
    (by simp [hs, h.checkedContext.topeScope])
    (fun _ hm => .assume (List.mem_cons_of_mem _ hm))

/-- A sorted argument supplies a substitution out of the guarded shape
context when the current topes entail the instantiated guard. -/
def ShapeContextMap.instantiate {ctx : Context} {J : Cube} {φ : Tope} {arg : CubeTerm}
    (sorted : CubeTyping ctx.cubes arg J)
    (hctx : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (hφ : TopeEntails ctx.cubes ctx.topes (φ.subst (CubeSubst.single sorted))) :
    ShapeContextMap ctx (ctx.withCubeGuard J φ) where
  cubes := CubeSubst.single sorted
  types := by
    change ctx.types =
      ((ctx.substCube (CubeSubst.weaken J ctx.cubes)).substCube (CubeSubst.single sorted)).types
    rw [Context.substCube_comp, CubeSubst.single_weaken, Context.substCube_id]
  sorted := hctx
  entails := by
    intro θ hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hφ
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
      have hinst : (ψ.subst (CubeSubst.weaken J ctx.cubes)).subst (CubeSubst.single sorted) = ψ := by
        rw [← Tope.subst_comp, CubeSubst.single_weaken, Tope.subst_id]
      exact hinst.symm ▸ TopeEntails.assume hψ

/-- The contractum of shape β has the same instantiated type as the application. -/
theorem Derivable.shapeBetaRhs {limits : UniverseLimits} {ctx : Context}
    {J : Cube} {φ : Tope} {A body : Expr} {arg : CubeTerm}
    (hctx : CheckedContext limits ctx) (sorted : CubeTyping ctx.cubes arg J)
    (hbody : Derivable limits (.hasType (ctx.withCubeGuard J φ) body A))
    (hφ : TopeEntails ctx.cubes ctx.topes (φ.subst (CubeSubst.single sorted))) :
    Derivable limits (.hasType ctx (body.substCube (CubeSubst.single sorted))
      (A.substCube (CubeSubst.single sorted))) :=
  hbody.reindexCube (ShapeContextMap.instantiate sorted hctx.topeScope hφ)

namespace ShapeTypingTests

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def context : Context := ⟨[.interval], [], [(.id, .var 0), (.id, .univ .zero)]⟩
private def guard : Tope := .eq (.var 0) (.var 1)
private def guardAtZero : Tope := .eq (.var 0) .zero
private def atZero : CubeSubst [] context.cubes :=
  CubeSubst.single (Ξ := []) CubeTyping.zero

private theorem telescope : CheckedTelescope limits context.types := by
  refine .cons (l := .zero) (.cons .nil ((PrincipalLevel.univ .zero).universeType ?_)) ?_
  · exact ⟨trivial, by decide⟩
  · exact (PrincipalLevel.var (i := 0) rfl).universeType ⟨trivial, by decide⟩

private theorem checked : CheckedContext limits context := .boundedContext rfl telescope

private theorem checkedGuard :
    CheckedContext limits (context.withCubeGuard .interval guard) :=
  .boundedContext rfl telescope

private theorem bodyType :
    Derivable limits (.isType (context.withCubeGuard .interval guard) (.var 1) .zero) :=
  .typeForm checkedGuard ((PrincipalLevel.var (i := 1) rfl).universeType ⟨trivial, by decide⟩)

private theorem bodyTerm :
    Derivable limits (.hasType (context.withCubeGuard .interval guard) (.var 0) (.var 1)) :=
  .var (A := .var 0) checkedGuard rfl

private theorem atOuter : CubeTyping context.cubes (.var 0) .interval := .var rfl

private theorem outerGuard :
    TopeEntails context.cubes context.topes (guard.subst (CubeSubst.single atOuter)) :=
  .eqRefl

example : Derivable limits (.isType context (.shapePi .interval guard (.var 1)) .zero) :=
  .shapeForm checked bodyType

theorem endpointTyping :
    Derivable limits (.hasType context (.shapeApp (.shapeLam .interval guard (.var 0)) (.var 0)) (.var 1)) :=
  .shapeApp atOuter (.shapeLam checked bodyType bodyTerm) outerGuard

example : Derivable limits (.convTerm context (.shapeApp (.shapeLam .interval guard (.var 0)) (.var 0))
    (.var 0) (.var 1)) :=
  .shapeBeta atOuter checked bodyType bodyTerm outerGuard

example : Derivable limits (.hasType context (.var 0) (.var 1)) :=
  Derivable.shapeBetaRhs checked atOuter bodyTerm outerGuard

-- The outer variable becomes zero. The bound variable and both ordinary
-- indices remain scoped, and the guard changes inside the shape binder.
example : Derivable limits (.hasType (context.substCube atZero)
    (.shapeApp (.shapeLam .interval guardAtZero (.var 0)) .zero) (.var 1)) :=
  endpointTyping.substCube atZero

example : Derivable limits (.hasType ({ context with topes := [.top] })
    (.shapeApp (.shapeLam .interval guard (.var 0)) (.var 0)) (.var 1)) :=
  endpointTyping.refineTopes rfl (by simp [Judgment.context, context])

example : verifyTopeCert [] [] .eqRefl (.eq .one .zero) = false := rfl
example : checkCubeTyping [] .star .interval = false := rfl

end ShapeTypingTests

end RzkCore
