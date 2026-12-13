import RzkCore.ShapeTyping

/-!
# Ordinary dependent functions

Ordinary binders extend the telescope with a checked type. The transport
proof works over the actual dependent annotation of each source variable.
Renamings act first, so lifting a substitution can weaken the typed
replacement expressions without assuming the substitution theorem.
-/

namespace RzkCore

/-- Change the ordinary telescope. -/
def Context.retype (ctx : Context) (types : TyCtx) : Context :=
  { ctx with types }

/-- Substitute terms in each expression of a judgment over the target telescope. -/
def Judgment.substTerm (j : Judgment) (Δ : TyCtx) (τ : TermSubst) : Judgment :=
  let replace := Expr.substTerm j.context.cubes τ
  match j with
  | .isContext ctx => .isContext (ctx.retype Δ)
  | .isType ctx A l => .isType (ctx.retype Δ) (replace A) l
  | .hasType ctx t A => .hasType (ctx.retype Δ) (replace t) (replace A)
  | .convType ctx A B => .convType (ctx.retype Δ) (replace A) (replace B)
  | .convTerm ctx t u A => .convTerm (ctx.retype Δ) (replace t) (replace u) (replace A)
  | .typeEq ctx A B l => .typeEq (ctx.retype Δ) (replace A) (replace B) l
  | .termEq ctx t u A => .termEq (ctx.retype Δ) (replace t) (replace u) (replace A)
  | .subType ctx A B c => .subType (ctx.retype Δ) (replace A) (replace B) (replace c)

private theorem Expr.renameTerm_as_subst (e : Expr) (Ξ : CubeCtx) (ρ : TermRenaming) :
    e.renameTerm ρ = e.substTerm Ξ (fun i => .var (ρ i)) := by
  rw [← Expr.substTerm_id (e.renameTerm ρ) Ξ, Expr.substTerm_renameTerm]

private theorem Expr.substTerm_lift_rename (e : Expr) (Ξ : CubeCtx) (τ : TermSubst) :
    (e.renameTerm Nat.succ).substTerm Ξ τ.lift = (e.substTerm Ξ τ).renameTerm Nat.succ := by
  rw [Expr.substTerm_renameTerm, Expr.renameTerm_substTerm]
  rfl

private theorem Expr.pathBinder_substTerm (A a : Expr) (Ξ : CubeCtx) (τ : TermSubst) :
    (A.pathBinder a).substTerm Ξ τ.lift =
      (A.substTerm Ξ τ).pathBinder (a.substTerm Ξ τ) := by
  simp only [Expr.pathBinder, Expr.substTerm, Expr.substTerm_lift_rename, TermSubst.lift]

private theorem Expr.forPath_afterTerm (B y p : Expr) (Ξ : CubeCtx) (τ : TermSubst) :
    (B.substTerm Ξ (TermSubst.forPath y p)).substTerm Ξ τ =
      (B.substTerm Ξ τ.lift.lift).substTerm Ξ
        (TermSubst.forPath (y.substTerm Ξ τ) (p.substTerm Ξ τ)) := by
  rw [Expr.substTerm_comp, Expr.substTerm_comp]
  congr
  funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · change τ i = (((τ i).renameTerm Nat.succ).renameTerm Nat.succ).substTerm Ξ
      (TermSubst.forPath (y.substTerm Ξ τ) (p.substTerm Ξ τ))
    rw [Expr.renameTerm_comp, Expr.substTerm_renameTerm]
    exact (Expr.substTerm_id _ _).symm

private theorem Expr.substTerm_single_after (e arg : Expr) (Ξ : CubeCtx) (τ : TermSubst) :
    (e.substTerm Ξ (TermSubst.single arg)).substTerm Ξ τ =
      (e.substTerm Ξ τ.lift).substTerm Ξ (TermSubst.single (arg.substTerm Ξ τ)) := by
  rw [Expr.substTerm_comp, Expr.substTerm_comp]
  congr
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      change τ i = ((τ i).renameTerm Nat.succ).substTerm Ξ (TermSubst.single (arg.substTerm Ξ τ))
      rw [Expr.substTerm_renameTerm]
      exact (Expr.substTerm_id _ _).symm

private theorem Expr.substCube_single_after_term {Ξ : CubeCtx} {J : Cube} {s : CubeTerm}
    (hs : CubeTyping Ξ s J) (e : Expr) (τ : TermSubst) :
    (e.substCube (CubeSubst.single hs)).substTerm Ξ τ =
      (e.substTerm (J :: Ξ) (τ.reindexCube (CubeSubst.weaken J Ξ))).substCube (CubeSubst.single hs) := by
  rw [Expr.substTerm_substCube]
  congr
  funext i
  simp only [TermSubst.reindexCube, ← Expr.substCube_comp, CubeSubst.single_weaken, Expr.substCube_id]

private theorem CheckedContext.annotationScope {limits : UniverseLimits} {Γ : Context}
    {A : Expr} (h : CheckedContext limits (Γ.withTerm A)) :
    A.checkScope Γ.cubes Γ.types.length = true := by
  have hs := h.checkScope
  simp only [Context.checkScope, Context.withTerm, TyCtx.checkScope, Bool.and_eq_true] at hs
  exact hs.2.2

private def guardWeakening (Γ : Context) (J : Cube) (φ : Tope)
    (hs : φ.checkScope (J :: Γ.cubes) = true)
    (hΓ : Γ.topes.all (Tope.checkScope Γ.cubes) = true) :
    ShapeContextMap (Γ.withCubeGuard J φ) Γ where
  cubes := CubeSubst.weaken J Γ.cubes
  types := rfl
  sorted := by
    simp only [Context.withCubeGuard, Context.substCube, List.all_cons, Bool.and_eq_true,
      TopeCtx.subst, List.all_eq_true] at hΓ ⊢
    refine ⟨hs, ?_⟩
    intro ψ hm
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hm
    exact θ.checkScope_subst _ (hΓ θ hθ)
  entails φ' hm := .assume (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))

/-- An ordinary substitution checks its target telescope and the type and
scope of each replacement in the full target context. -/
structure CheckedTermSubst (limits : UniverseLimits) (Γ : Context) (Δ : TyCtx)
    (τ : TermSubst) : Prop where
  target : CheckedContext limits (Γ.retype Δ)
  scopeProof : τ.Scoped Γ.cubes Γ.types.length Δ.length
  imageTyping : ∀ i A, Γ.types[i]? = some (.id, A) →
    Derivable limits (.hasType (Γ.retype Δ) (τ i)
      ((A.renameTerm (fun j => j + (i + 1))).substTerm Γ.cubes τ))

private theorem CheckedTermSubst.universeMember {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {τ : TermSubst} (s : CheckedTermSubst limits Γ Δ τ) {A : Expr} {l : Level}
    (h : UniverseType limits Γ.types A l) :
    Derivable limits (.hasType (Γ.retype Δ) (A.substTerm Γ.cubes τ) (.univ l)) := by
  obtain ⟨k, hp, hk, hl, hle⟩ := h
  cases hp with
  | univ => exact .universeMember s.target ⟨_, .univ _, hk, hl, hle⟩
  | var hget => exact .memberLift (s.imageTyping _ _ hget) hl hle

private structure TermAction (limits : UniverseLimits) where
  map : Context → TyCtx → TermSubst → Prop
  checked {Γ Δ τ} : map Γ Δ τ → CheckedTermSubst limits Γ Δ τ
  liftTerm {Γ Δ τ A l} :
    map Γ Δ τ →
    Derivable limits (.isType (Γ.retype Δ) (A.substTerm Γ.cubes τ) l) →
    A.checkScope Γ.cubes Γ.types.length = true →
    map (Γ.withTerm A) ((.id, A.substTerm Γ.cubes τ) :: Δ) τ.lift
  liftCube {Γ Δ τ J φ} :
    map Γ Δ τ → φ.checkScope (J :: Γ.cubes) = true →
    map (Γ.withCubeGuard J φ) ((Γ.retype Δ).withCubeGuard J φ).types
      (τ.reindexCube (CubeSubst.weaken J Γ.cubes))
  liftFace {Γ Δ τ φ} :
    map Γ Δ τ → φ.checkScope Γ.cubes = true → map (Γ.withFace φ) Δ τ

private theorem Derivable.reindexTerms {limits : UniverseLimits} (action : TermAction limits)
    {j : Judgment} (h : Derivable limits j) {Δ : TyCtx} {τ : TermSubst}
    (map : action.map j.context Δ τ) : Derivable limits (j.substTerm Δ τ) := by
  induction h generalizing Δ τ with
  | boundedContext _ _ => exact (action.checked map).target
  | extendContext _ _ _ _ _ => exact (action.checked map).target
  | @typeForm ctx A l _ hA _ =>
      have hl : limits.Allows l := by
        obtain ⟨_, _, _, ha, _⟩ := hA
        exact ha
      exact .typeOfMember ((action.checked map).universeMember hA) hl
  | universeMember _ hA _ => exact (action.checked map).universeMember hA
  | typeLift _ hj hle ih => exact .typeLift (ih map) hj hle
  | typeOfMember _ hl ih => exact .typeOfMember (ih map) hl
  | memberOfType _ ih => exact .memberOfType (ih map)
  | memberLift _ hj hle ih => exact .memberLift (ih map) hj hle
  | var _ hget _ => exact (action.checked map).imageTyping _ _ hget
  | piForm _ hB hk ihA ihB =>
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      exact .piForm (ihA map) (ihB under) hk
  | piLam hA hB _ ihA ihB ihbody =>
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      exact .piLam (ihA map) (ihB under) (ihbody under)
  | @piApp ctx A B f arg _ _ ihf iharg =>
      change action.map ctx Δ τ at map
      change Derivable limits (.hasType (ctx.retype Δ)
        (.app (f.substTerm ctx.cubes τ) (arg.substTerm ctx.cubes τ))
        ((B.substTerm ctx.cubes (TermSubst.single arg)).substTerm ctx.cubes τ))
      exact (Expr.substTerm_single_after B arg ctx.cubes τ).symm ▸
        Derivable.piApp (ihf map) (iharg map)
  | typeRefl _ hscope ih =>
      exact .typeRefl (ih map) (Expr.checkScope_substTerm (action.checked map).scopeProof hscope)
  | termRefl _ ih => exact .termRefl (ih map)
  | piCongr hA _ _ _ hCod ihA ih ih' ihDom ihCod =>
      have under := action.liftTerm map (ihA map) hCod.checkedContext.annotationScope
      exact .piCongr (ihA map) (ih map) (ih' map) (ihDom map) (ihCod under)
  | @piBeta ctx A B body arg l k _ hB _ _ hscope ihA ihB ihbody iharg =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      change Derivable limits (.convTerm (ctx.retype Δ)
        (.app (.lam (A.substTerm ctx.cubes τ) (body.substTerm ctx.cubes τ.lift))
          (arg.substTerm ctx.cubes τ))
        ((body.substTerm ctx.cubes (TermSubst.single arg)).substTerm ctx.cubes τ)
        ((B.substTerm ctx.cubes (TermSubst.single arg)).substTerm ctx.cubes τ))
      have hbeta := Derivable.piBeta (ihA map) (ihB under) (ihbody under) (iharg map)
        (Expr.checkScope_substTerm (action.checked map).scopeProof hscope)
      exact (Expr.substTerm_single_after body arg ctx.cubes τ).symm ▸
        (Expr.substTerm_single_after B arg ctx.cubes τ).symm ▸ hbeta
  | sigmaForm _ hB hk ihA ihB =>
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      exact .sigmaForm (ihA map) (ihB under) hk
  | @sigmaPair ctx A B a b l k _ hB _ _ ihA ihB iha ihb =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      exact .sigmaPair (ihA map) (ihB under) (iha map)
        (Expr.substTerm_single_after B a ctx.cubes τ ▸ ihb map)
  | sigmaFst _ ih => exact .sigmaFst (ih map)
  | @sigmaSnd ctx A B p _ ih =>
      change action.map ctx Δ τ at map
      simp only [Judgment.substTerm, Judgment.context]
      rw [Expr.substTerm_single_after B (.fst p) ctx.cubes τ]
      exact .sigmaSnd (ih map)
  | sigmaFstBeta _ _ ihp iha => exact .sigmaFstBeta (ihp map) (iha map)
  | @familyCongr ctx A B a b l k _ hB _ _ _ hsB hsa hsb ihA ihB iha ihb ihEq =>
      change action.map ctx Δ τ at map
      have hA := hB.checkedContext.annotationScope
      have renamed := action.checked map
      have under := action.liftTerm map (ihA map) hA
      have congruence := Derivable.familyCongr (ihA map) (ihB under) (iha map) (ihb map) (ihEq map)
        (Expr.checkScope_substTerm renamed.scopeProof.lift hsB)
        (Expr.checkScope_substTerm renamed.scopeProof hsa)
        (Expr.checkScope_substTerm renamed.scopeProof hsb)
      simp only [Judgment.substTerm, Judgment.context]
      rw [Expr.substTerm_single_after B a ctx.cubes τ, Expr.substTerm_single_after B b ctx.cubes τ]
      exact congruence
  | @sigmaSndConvert ctx B a b k _ _ _ ihb ihType ihEq =>
      change action.map ctx Δ τ at map
      have component := ihb map
      have formed := ihType map
      have fibers := ihEq map
      simp only [Judgment.substTerm, Judgment.context] at component formed fibers ⊢
      rw [Expr.substTerm_single_after B a ctx.cubes τ] at component fibers
      rw [Expr.substTerm_single_after B (.fst (.pair a b)) ctx.cubes τ] at formed fibers ⊢
      exact .sigmaSndConvert component formed fibers
  | @sigmaSndBeta ctx A B a b _ _ ihp ihb =>
      change action.map ctx Δ τ at map
      have component := ihb map
      simp only [Judgment.substTerm, Judgment.context] at component ⊢
      rw [Expr.substTerm_single_after B (.fst (.pair a b)) ctx.cubes τ] at component ⊢
      exact .sigmaSndBeta (ihp map) component
  | shapeForm _ hA ihctx ihA =>
      exact .shapeForm (ihctx map) (ihA (action.liftCube map hA.guardScope))
  | shapeLam _ hA _ ihctx ihA ihbody =>
      have under := action.liftCube map hA.guardScope
      exact .shapeLam (ihctx map) (ihA under) (ihbody under)
  | @shapeApp ctx J φ A f arg sorted _ hφ ih =>
      change action.map ctx Δ τ at map
      change Derivable limits (.hasType (ctx.retype Δ) (.shapeApp (f.substTerm ctx.cubes τ) arg)
        ((A.substCube (CubeSubst.single sorted)).substTerm ctx.cubes τ))
      exact (Expr.substCube_single_after_term sorted A τ).symm ▸
        Derivable.shapeApp (ctx := ctx.retype Δ) sorted (ih map) hφ
  | @shapeBeta ctx J φ A body l arg sorted _ hA _ hφ ihctx ihA ihbody =>
      change action.map ctx Δ τ at map
      have under := action.liftCube map hA.guardScope
      change Derivable limits (.convTerm (ctx.retype Δ)
        (.shapeApp (.shapeLam J φ (body.substTerm (J :: ctx.cubes)
          (τ.reindexCube (CubeSubst.weaken J ctx.cubes)))) arg)
        ((body.substCube (CubeSubst.single sorted)).substTerm ctx.cubes τ)
        ((A.substCube (CubeSubst.single sorted)).substTerm ctx.cubes τ))
      have hbeta := Derivable.shapeBeta (ctx := ctx.retype Δ) sorted (ihctx map) (ihA under) (ihbody under) hφ
      exact (Expr.substCube_single_after_term sorted body τ).symm ▸
        (Expr.substCube_single_after_term sorted A τ).symm ▸ hbeta
  | subRefl _ ih => exact .subRefl (ih map)
  | restrictForget _ ih => exact .restrictForget (ih map)
  | restrictForm _ ha ihA iha =>
      exact .restrictForm (ihA map) (iha (action.liftFace map ha.checkedContext.faceScope))
  | restrictIntro _ _ hb ihR iht ihb =>
      exact .restrictIntro (ihR map) (iht map) (ihb (action.liftFace map hb.checkedContext.faceScope))
  | coerceApp _ _ _ ihc ihB iht => exact .coerceApp (ihc map) (ihB map) (iht map)
  | restrictBoundary _ ha _ hφ ihA iha iht =>
      exact .restrictBoundary (ihA map) (iha (action.liftFace map ha.checkedContext.faceScope))
        (iht map) hφ
  | unitForm _ h ih => exact .unitForm (ih map) h
  | unitIntro _ h ih => exact .unitIntro (ih map) h
  | unitEta _ ih => exact .unitEta (ih map)
  | recBot _ h ih => exact .recBot (ih map) h
  | termEqOfBot _ _ h iha ihb => exact .termEqOfBot (iha map) (ihb map) h
  | recOr _ ha hb _ hcover ihA iha ihb ihEq =>
      have left := action.liftFace map ha.checkedContext.faceScope
      have right := action.liftFace map hb.checkedContext.faceScope
      exact .recOr (ihA map) (iha left) (ihb right)
        (ihEq (action.liftFace left hb.checkedContext.faceScope)) hcover
  | recOrBetaLeft _ ha h ih iha =>
      exact .recOrBetaLeft (ih map) (iha (action.liftFace map ha.checkedContext.faceScope)) h
  | recOrBetaRight _ hb h ih ihb =>
      exact .recOrBetaRight (ih map) (ihb (action.liftFace map hb.checkedContext.faceScope)) h
  | idForm _ _ _ ihA iha ihy => exact .idForm (ihA map) (iha map) (ihy map)
  | idRefl _ _ ihA iha => exact .idRefl (ihA map) (iha map)
  | @idElim ctx A a B d y p l k _ _ hId hB _ _ _ ihA iha ihId ihB ihd ihy ihp =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hId.checkedContext.annotationScope
      have tId := ihId under
      have hd := ihd map
      have motive := action.liftTerm (A := A.pathBinder a) under tId hB.checkedContext.annotationScope
      erw [Expr.pathBinder_substTerm A a ctx.cubes τ] at motive
      simp only [Judgment.substTerm, Judgment.context, Expr.pathBinder_substTerm] at tId
      simp only [Judgment.substTerm, Judgment.context] at hd ⊢
      rw [Expr.forPath_afterTerm B a (.refl a) ctx.cubes τ] at hd
      rw [Expr.forPath_afterTerm B y p ctx.cubes τ]
      exact .idElim (ihA map) (iha map) tId (ihB motive) hd (ihy map) (ihp map)
  | @idBeta ctx A a B d l k _ _ hId hB _ ihA iha ihId ihB ihd =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hId.checkedContext.annotationScope
      have tId := ihId under
      have hd := ihd map
      have motive := action.liftTerm (A := A.pathBinder a) under tId hB.checkedContext.annotationScope
      erw [Expr.pathBinder_substTerm A a ctx.cubes τ] at motive
      simp only [Judgment.substTerm, Judgment.context, Expr.pathBinder_substTerm] at tId
      simp only [Judgment.substTerm, Judgment.context] at hd ⊢
      rw [Expr.forPath_afterTerm B a (.refl a) ctx.cubes τ] at hd ⊢
      exact .idBeta (ihA map) (iha map) tId (ihB motive) hd

  | typeEqStep _ _ _ ihA ihB ihEq => exact .typeEqStep (ihA map) (ihB map) (ihEq map)
  | termEqStep _ _ _ iha ihb ihEq => exact .termEqStep (iha map) (ihb map) (ihEq map)
  | typeSymm _ ih => exact .typeSymm (ih map)
  | typeTrans _ _ ihAB ihBC => exact .typeTrans (ihAB map) (ihBC map)
  | termSymm _ ih => exact .termSymm (ih map)
  | termTrans _ _ ihab ihbc => exact .termTrans (ihab map) (ihbc map)
  | codeCongr _ _ _ hsA hsB ihA ihB ihEq =>
      let wellScoped := (action.checked map).scopeProof
      exact .codeCongr (ihA map) (ihB map) (ihEq map)
        (Expr.checkScope_substTerm wellScoped hsA) (Expr.checkScope_substTerm wellScoped hsB)
  | typeEqCodes _ ih => exact .typeEqCodes (ih map)
  | typeEqLift _ hBound hLe ih => exact .typeEqLift (ih map) hBound hLe
  | piTypeCongr _ _ _ _ hCod ihA ihAB ihAB' ihDom ihCod =>
      exact .piTypeCongr (ihA map) (ihAB map) (ihAB' map) (ihDom map)
        (ihCod (action.liftTerm map (ihA map) hCod.checkedContext.annotationScope))
  | sigmaCongr _ _ _ _ hCod ihA ihAB ihAB' ihDom ihCod =>
      exact .sigmaCongr (ihA map) (ihAB map) (ihAB' map) (ihDom map)
        (ihCod (action.liftTerm map (ihA map) hCod.checkedContext.annotationScope))
  | @familyTypeCongr ctx A B a b l k _ hB _ hsB hsa hsb ihA ihB ihEq =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      have congruence := Derivable.familyTypeCongr (ihA map) (ihB under) (ihEq map)
        (Expr.checkScope_substTerm (action.checked under).scopeProof hsB)
        (Expr.checkScope_substTerm (action.checked map).scopeProof hsa)
        (Expr.checkScope_substTerm (action.checked map).scopeProof hsb)
      simp only [Judgment.substTerm, Judgment.context]
      rw [Expr.substTerm_single_after B a ctx.cubes τ, Expr.substTerm_single_after B b ctx.cubes τ]
      exact congruence
  | shapeCongr _ _ hEq ihA ihB ihEq =>
      exact .shapeCongr (ihA map) (ihB map) (ihEq (action.liftCube map hEq.checkedContext.guardScope))
  | reflCongr _ _ _ hl hr e => exact .reflCongr (hl map) (hr map) (e map)
  | @idElimCongr ctx A a B d d' y y' p p' _ _ _ _ _ hl hr hd hy hp =>
      change action.map ctx Δ τ at map
      have left := hl map
      have right := hr map
      have method := hd map
      simp only [Judgment.substTerm, Judgment.context] at left right method ⊢
      rw [Expr.forPath_afterTerm B y p ctx.cubes τ] at left right ⊢
      rw [Expr.forPath_afterTerm B a (.refl a) ctx.cubes τ] at method
      exact .idElimCongr left right method (hy map) (hp map)
  | idCongr _ _ _ _ _ hsA hsB ihA ihB ihType iha ihb =>
      let wellScoped := (action.checked map).scopeProof
      exact .idCongr (ihA map) (ihB map) (ihType map) (iha map) (ihb map)
        (Expr.checkScope_substTerm wellScoped hsA) (Expr.checkScope_substTerm wellScoped hsB)
  | @restrictCongr ctx A B a b φ ψ l _ _ _ _ hForward hBack hsA hsB ihA ihB ihType ihEq =>
      let wellScoped := (action.checked map).scopeProof
      have sortedLeft : φ.checkScope ctx.cubes = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsA).1).2
      have sortedRight : ψ.checkScope ctx.cubes = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsB).1).2
      let left := action.liftFace map sortedLeft
      exact .restrictCongr (ihA map) (ihB map) (ihType map)
        (ihEq (action.liftFace left sortedRight)) hForward hBack
        (Expr.checkScope_substTerm wellScoped hsA) (Expr.checkScope_substTerm wellScoped hsB)
  | lamCongr _ hB _ ihA ihB ihEq =>
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      exact .lamCongr (ihA map) (ihB under) (ihEq under)
  | @pairCongr ctx A B a a' b b' _ _ _ _ ihp ihq iha ihb =>
      change action.map ctx Δ τ at map
      have seconds := ihb map
      simp only [Judgment.substTerm, Judgment.context] at seconds
      rw [Expr.substTerm_single_after B a ctx.cubes τ] at seconds
      exact .pairCongr (ihp map) (ihq map) (iha map) seconds
  | fstCongr _ ih => exact .fstCongr (ih map)
  | @sndCongr ctx A B p q l _ _ same ih ihe =>
      change action.map ctx Δ τ at map
      have e := ihe map
      have stable := same.imp (congrArg (fun C => C.substTerm ctx.cubes τ))
        (fun h => Expr.transportTarget_substTerm h ctx.cubes τ)
      simp only [Judgment.substTerm, Judgment.context] at e ⊢
      rw [Expr.substTerm_single_after B (.fst p) ctx.cubes τ] at e stable ⊢
      rw [Expr.substTerm_single_after B (.fst q) ctx.cubes τ] at e stable
      exact .sndCongr (ih map) e stable
  | @appCongrAt ctx A B f g a b l _ _ _ same ihf iha ihe =>
      change action.map ctx Δ τ at map
      have e := ihe map
      have stable := same.imp (congrArg (fun C => C.substTerm ctx.cubes τ))
        (fun h => Expr.transportTarget_substTerm h ctx.cubes τ)
      simp only [Judgment.substTerm, Judgment.context] at e ⊢
      rw [Expr.substTerm_single_after B a ctx.cubes τ] at e stable ⊢
      rw [Expr.substTerm_single_after B b ctx.cubes τ] at e stable
      exact .appCongrAt (ihf map) (iha map) e stable
  | @appCongr ctx A B f g a _ _ ihEq iha =>
      change action.map ctx Δ τ at map
      simp only [Judgment.substTerm, Judgment.context]
      rw [Expr.substTerm_single_after B a ctx.cubes τ]
      exact .appCongr (ihEq map) (iha map)
  | @sigmaEta ctx A B p l k _ hB _ ihA ihB ihp =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      exact .sigmaEta (ihA map) (ihB under) (ihp map)
  | @piEta ctx A B f g l k _ hB _ _ _ ihA ihB ihf ihg ihEq =>
      change action.map ctx Δ τ at map
      have under := action.liftTerm map (ihA map) hB.checkedContext.annotationScope
      apply Derivable.piEta (ihA map) (ihB under) (ihf map) (ihg map)
      have e := ihEq under
      simp only [Judgment.substTerm, Judgment.context, Context.withTerm, Expr.atTermVar_substTerm] at e
      exact e
  | @shapeEta ctx J φ A f g l hA _ _ _ ihA ihf ihg ihEq =>
      change action.map ctx Δ τ at map
      have under := action.liftCube map hA.guardScope
      apply Derivable.shapeEta (ctx := ctx.retype Δ) (J := J) (φ := φ) (ihA under) (ihf map) (ihg map)
      have e := ihEq under
      simp only [Judgment.substTerm, Judgment.context, Context.withCubeGuard, Context.substCube,
        Expr.atCubeVar_substTerm] at e
      exact e
  | @shapeAppCongr ctx J φ A f g arg sorted _ hφ ih =>
      change action.map ctx Δ τ at map
      change Derivable limits (.termEq (ctx.retype Δ) (.shapeApp (f.substTerm ctx.cubes τ) arg)
        (.shapeApp (g.substTerm ctx.cubes τ) arg)
        ((A.substCube (CubeSubst.single sorted)).substTerm ctx.cubes τ))
      exact (Expr.substCube_single_after_term sorted A τ).symm ▸
        Derivable.shapeAppCongr (ctx := ctx.retype Δ) sorted (ih map) hφ
  | @shapeAppCongrAt ctx J φ A f r t left right level hscope _ hleft hright heq same _ ihf ihEq =>
      change action.map ctx Δ τ at map
      change Derivable limits (.termEq (ctx.retype Δ)
        (.shapeApp (f.substTerm ctx.cubes τ) r) (.shapeApp (f.substTerm ctx.cubes τ) t)
        ((A.substCube (CubeSubst.single left)).substTerm ctx.cubes τ))
      rw [Expr.substCube_single_after_term left A τ]
      refine Derivable.shapeAppCongrAt (ctx := ctx.retype Δ) left right level
        hscope (ihf map) hleft hright heq ?_ ?_
      · cases level with
        | none =>
            erw [← Expr.substCube_single_after_term right A τ,
              ← Expr.substCube_single_after_term left A τ]
            exact congrArg (fun C => C.substTerm ctx.cubes τ) same
        | some _ =>
            erw [← Expr.substCube_single_after_term left A τ]
            exact Expr.transportTarget_substTerm same ctx.cubes τ
      · intro l hl
        erw [← Expr.substCube_single_after_term right A τ,
          ← Expr.substCube_single_after_term left A τ]
        exact ihEq l hl map
  | forgetCongr _ _ _ ihA ihR e => exact .forgetCongr (ihA map) (ihR map) (e map)
  | forgetIntro _ _ _ _ ihA ihR iht ihu => exact .forgetIntro (ihA map) (ihR map) (iht map) (ihu map)
  | restrictExt _ _ _ _ _ ihA ihR iht ihu e =>
      exact .restrictExt (ihA map) (ihR map) (iht map) (ihu map) (e map)
  | castCongr _ _ ihType ihTerm => exact .castCongr (ihType map) (ihTerm map)
  | termCover _ _ hLeft hRight hcover iha ihb ihLeft ihRight =>
      exact .termCover (iha map) (ihb map)
        (ihLeft (action.liftFace map hLeft.checkedContext.faceScope))
        (ihRight (action.liftFace map hRight.checkedContext.faceScope)) hcover
  | subConv _ ih => exact .subConv (ih map)
  | transport _ _ h ih e =>
      exact .transport (ih map) (e map) (Expr.transportTarget_substTerm h _ _)
  | restrictIntroEq _ _ hb ihR iht ihb =>
      exact .restrictIntroEq (ihR map) (iht map) (ihb (action.liftFace map hb.checkedContext.faceScope))
  | recOrEq _ ha hb _ hcover ihA iha ihb ihEq =>
      have left := action.liftFace map ha.checkedContext.faceScope
      have right := action.liftFace map hb.checkedContext.faceScope
      exact .recOrEq (ihA map) (iha left) (ihb right)
        (ihEq (action.liftFace left hb.checkedContext.faceScope)) hcover

/-- A renaming sends each index to a target variable whose weakened
annotation is the renamed source annotation. -/
structure CheckedTermRenaming (limits : UniverseLimits) (Γ : Context)
    (Δ : TyCtx) (ρ : TermRenaming) : Prop where
  target : CheckedContext limits (Γ.retype Δ)
  scopeProof : ∀ ⦃i⦄, i < Γ.types.length → ρ i < Δ.length
  lookup : ∀ i A, Γ.types[i]? = some (.id, A) → ∃ B,
    Δ[ρ i]? = some (.id, B) ∧
    (A.renameTerm (fun j => j + (i + 1))).renameTerm ρ =
      B.renameTerm (fun j => j + (ρ i + 1))

private theorem CheckedTermRenaming.checkedSubst {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {ρ : TermRenaming} (r : CheckedTermRenaming limits Γ Δ ρ) :
    CheckedTermSubst limits Γ Δ (fun i => .var (ρ i)) where
  target := r.target
  scopeProof _ hi := decide_eq_true (r.scopeProof hi)
  imageTyping i A h := by
    obtain ⟨B, hB, hEq⟩ := r.lookup i A h
    rw [← Expr.renameTerm_as_subst, hEq]
    exact .var r.target hB

private theorem Expr.renameTerm_shift_lift (e : Expr) (ρ : TermRenaming) (i : Nat) :
    ((e.renameTerm (fun j => j + (i + 1))).renameTerm ρ).renameTerm Nat.succ =
      (e.renameTerm (fun j => j + ((i + 1) + 1))).renameTerm ρ.lift := by
  simp only [Expr.renameTerm_comp]
  rfl

private theorem CheckedTermRenaming.liftTerm {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {ρ : TermRenaming} (r : CheckedTermRenaming limits Γ Δ ρ)
    {A : Expr} {l : Level} (hA : Derivable limits (.isType (Γ.retype Δ) (A.renameTerm ρ) l))
    (hs : A.checkScope Γ.cubes Γ.types.length = true) :
    CheckedTermRenaming limits (Γ.withTerm A) ((.id, A.renameTerm ρ) :: Δ) ρ.lift where
  target := .extendContext r.target hA (Expr.checkScope_renameTerm r.scopeProof hs)
  scopeProof := by
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (r.scopeProof (Nat.lt_of_succ_lt_succ hi))
  lookup := by
    intro i B hget
    cases i with
    | zero =>
        change some (Modality.id, A) = some (Modality.id, B) at hget
        cases hget
        refine ⟨A.renameTerm ρ, rfl, ?_⟩
        simp only [Expr.renameTerm_comp]
        rfl
    | succ i =>
        obtain ⟨C, hC, hEq⟩ := r.lookup i B hget
        refine ⟨C, hC, ?_⟩
        rw [← Expr.renameTerm_shift_lift, hEq, Expr.renameTerm_comp]
        rfl

private theorem guarded_lookup {Γ : Context} {J : Cube} {φ : Tope} {i : Nat} {B : Expr}
    (h : (Γ.withCubeGuard J φ).types[i]? = some (.id, B)) :
    ∃ A, Γ.types[i]? = some (.id, A) ∧
      B = A.substCube (CubeSubst.weaken J Γ.cubes) := by
  simp only [Context.withCubeGuard, Context.substCube, List.getElem?_map] at h
  cases hh : Γ.types[i]? with
  | none => simp [hh] at h
  | some entry =>
      obtain ⟨mode, A⟩ := entry
      simp only [hh, Option.map, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨A, by rw [h.1], h.2.symm⟩

private theorem CheckedTermRenaming.liftCube {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {ρ : TermRenaming} (r : CheckedTermRenaming limits Γ Δ ρ)
    {J : Cube} {φ : Tope} (hφ : φ.checkScope (J :: Γ.cubes) = true) :
    CheckedTermRenaming limits (Γ.withCubeGuard J φ) ((Γ.retype Δ).withCubeGuard J φ).types ρ where
  target := r.target.reindexCube (guardWeakening _ J φ hφ r.target.topeScope)
  scopeProof := by
    simpa only [Context.withCubeGuard, Context.substCube, Context.retype, List.length_map] using r.scopeProof
  lookup := by
    intro i B hget
    obtain ⟨A, hA, rfl⟩ := guarded_lookup hget
    obtain ⟨C, hC, hEq⟩ := r.lookup i A hA
    refine ⟨C.substCube (CubeSubst.weaken J Γ.cubes), ?_, ?_⟩
    · simp [Context.withCubeGuard, Context.substCube, Context.retype, List.getElem?_map, hC]
    · rw [← Expr.renameTerm_substCube, ← Expr.renameTerm_substCube, hEq, Expr.renameTerm_substCube]

private def renamingAction (limits : UniverseLimits) : TermAction limits where
  map Γ Δ τ := ∃ ρ, CheckedTermRenaming limits Γ Δ ρ ∧ τ = fun i => .var (ρ i)
  checked h := by
    obtain ⟨ρ, r, rfl⟩ := h
    exact r.checkedSubst
  liftTerm h hA hs := by
    obtain ⟨ρ, r, rfl⟩ := h
    rw [← Expr.renameTerm_as_subst] at hA ⊢
    exact ⟨ρ.lift, r.liftTerm hA hs, by funext i; cases i <;> rfl⟩
  liftCube h hφ := by
    obtain ⟨ρ, r, rfl⟩ := h
    exact ⟨ρ, r.liftCube hφ, rfl⟩
  liftFace h hs := by
    obtain ⟨ρ, r, rfl⟩ := h
    exact ⟨ρ, ⟨r.target.assumeFace hs, r.scopeProof, r.lookup⟩, rfl⟩

/-- Well-typed renamings preserve typed judgments. -/
theorem Derivable.renameTerms {limits : UniverseLimits} {j : Judgment} (h : Derivable limits j)
    {Δ : TyCtx} {ρ : TermRenaming} (renamingProof : CheckedTermRenaming limits j.context Δ ρ) :
    Derivable limits (j.substTerm Δ (fun i => .var (ρ i))) :=
  h.reindexTerms (renamingAction limits) ⟨ρ, renamingProof, rfl⟩

private theorem weakening {limits : UniverseLimits} {Γ : Context} {A : Expr} {l : Level}
    (hctx : CheckedContext limits Γ) (hA : Derivable limits (.isType Γ A l))
    (hs : A.checkScope Γ.cubes Γ.types.length = true) :
    CheckedTermRenaming limits Γ (Γ.withTerm A).types Nat.succ where
  target := .extendContext hctx hA hs
  scopeProof := by
    intro i hi
    exact Nat.succ_lt_succ hi
  lookup _ B h := ⟨B, h, by rw [Expr.renameTerm_comp]; rfl⟩

/-- Adding a checked declaration at the head preserves typing by weakening
the old indices. -/
theorem Derivable.weakenTerm {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) {A : Expr} {l : Level}
    (hA : Derivable limits (.isType j.context A l))
    (hs : A.checkScope j.context.cubes j.context.types.length = true) :
    Derivable limits (j.substTerm (j.context.withTerm A).types (fun i => .var (i + 1))) :=
  h.renameTerms (weakening h.checkedContext hA hs)

/-- Extend a substitution by a variable whose annotation is reindexed by that substitution. -/
theorem CheckedTermSubst.liftTerm {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {τ : TermSubst} (s : CheckedTermSubst limits Γ Δ τ)
    {A : Expr} {l : Level} (hA : Derivable limits (.isType (Γ.retype Δ) (A.substTerm Γ.cubes τ) l))
    (hs : A.checkScope Γ.cubes Γ.types.length = true) :
    CheckedTermSubst limits (Γ.withTerm A) ((.id, A.substTerm Γ.cubes τ) :: Δ) τ.lift := by
  have hs' := Expr.checkScope_substTerm s.scopeProof hs
  have target := Derivable.extendContext s.target hA hs'
  refine ⟨target, s.scopeProof.lift, ?_⟩
  intro i B hget
  cases i with
  | zero =>
      change some (Modality.id, A) = some (Modality.id, B) at hget
      cases hget
      change Derivable limits (.hasType ((Γ.retype Δ).withTerm (A.substTerm Γ.cubes τ)) (.var 0)
        ((A.renameTerm Nat.succ).substTerm Γ.cubes τ.lift))
      rw [Expr.substTerm_lift_rename]
      exact .var target rfl
  | succ i =>
      have hval : Derivable limits (.hasType (Γ.retype Δ) (τ i)
          ((B.renameTerm (fun j => j + (i + 1))).substTerm Γ.cubes τ)) :=
        s.imageTyping i B hget
      have hweak := hval.weakenTerm hA hs'
      change Derivable limits (.hasType ((Γ.retype Δ).withTerm (A.substTerm Γ.cubes τ))
        ((τ i).renameTerm Nat.succ)
        ((B.renameTerm (fun j => j + ((i + 1) + 1))).substTerm Γ.cubes τ.lift))
      have hann :
          B.renameTerm (fun j => j + ((i + 1) + 1)) =
            (B.renameTerm (fun j => j + (i + 1))).renameTerm Nat.succ := by
        rw [Expr.renameTerm_comp]
        rfl
      rw [hann, Expr.substTerm_lift_rename, Expr.renameTerm_as_subst, Expr.renameTerm_as_subst]
      exact hweak

theorem CheckedTermSubst.liftCube {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {τ : TermSubst} (s : CheckedTermSubst limits Γ Δ τ)
    {J : Cube} {φ : Tope} (hφ : φ.checkScope (J :: Γ.cubes) = true) :
    CheckedTermSubst limits (Γ.withCubeGuard J φ) ((Γ.retype Δ).withCubeGuard J φ).types
      (τ.reindexCube (CubeSubst.weaken J Γ.cubes)) where
  target := s.target.reindexCube (guardWeakening _ J φ hφ s.target.topeScope)
  scopeProof := by
    simpa only [Context.withCubeGuard, Context.substCube, Context.retype, List.length_map] using
      s.scopeProof.reindexCube (CubeSubst.weaken J Γ.cubes)
  imageTyping := by
    intro i B hget
    obtain ⟨A, hA, rfl⟩ := guarded_lookup hget
    let σ := CubeSubst.weaken J Γ.cubes
    change Derivable limits (.hasType ((Γ.retype Δ).withCubeGuard J φ) ((τ i).substCube σ)
      (((A.substCube σ).renameTerm (fun j => j + (i + 1))).substTerm (J :: Γ.cubes)
        (τ.reindexCube σ)))
    rw [← Expr.renameTerm_substCube, ← Expr.substTerm_substCube]
    exact (s.imageTyping i A hA).reindexCube (guardWeakening _ J φ hφ s.target.topeScope)

private def substitutionAction (limits : UniverseLimits) : TermAction limits where
  map Γ Δ τ := CheckedTermSubst limits Γ Δ τ
  checked h := h
  liftTerm h hA hs := h.liftTerm hA hs
  liftCube h hφ := h.liftCube hφ
  liftFace h hs :=
    ⟨h.target.assumeFace hs, h.scopeProof, fun i A hget => (h.imageTyping i A hget).assumeFace hs⟩

/-- Well-typed ordinary substitution preserves derivability, including when
the codomain contains the bound index. -/
theorem Derivable.substTerm {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) {Δ : TyCtx} {τ : TermSubst}
    (substitution : CheckedTermSubst limits j.context Δ τ) :
    Derivable limits (j.substTerm Δ τ) :=
  h.reindexTerms (substitutionAction limits) substitution

/-- A typed, scoped term induces a substitution for the newest variable. -/
theorem CheckedTermSubst.single {limits : UniverseLimits} {Γ : Context} {A arg : Expr}
    (harg : Derivable limits (.hasType Γ arg A))
    (hs : arg.checkScope Γ.cubes Γ.types.length = true) :
    CheckedTermSubst limits (Γ.withTerm A) Γ.types (TermSubst.single arg) where
  target := harg.checkedContext
  scopeProof := TermSubst.single_scoped hs
  imageTyping := by
    intro i B hget
    cases i with
    | zero =>
        change some (Modality.id, A) = some (Modality.id, B) at hget
        cases hget
        change Derivable limits (.hasType Γ arg ((A.renameTerm Nat.succ).substTerm Γ.cubes (TermSubst.single arg)))
        rw [Expr.substTerm_renameTerm]
        change Derivable limits (.hasType Γ arg (A.substTerm Γ.cubes Expr.var))
        rw [Expr.substTerm_id]
        exact harg
    | succ i =>
        change Derivable limits (.hasType Γ (.var i)
          ((B.renameTerm (fun j => j + ((i + 1) + 1))).substTerm Γ.cubes (TermSubst.single arg)))
        rw [Expr.substTerm_renameTerm]
        change Derivable limits (.hasType Γ (.var i)
          (B.substTerm Γ.cubes (fun j => .var (j + (i + 1)))))
        rw [← Expr.renameTerm_as_subst]
        exact .var harg.checkedContext hget

/-- The endpoint and its based identity annotation form the motive telescope. -/
theorem Derivable.idPathBinder {limits : UniverseLimits} {Γ : Context} {A a : Expr} {l : Level}
    (hA : Derivable limits (.isType Γ A l)) (ha : Derivable limits (.hasType Γ a A))
    (hs : A.checkScope Γ.cubes Γ.types.length = true) :
    Derivable limits (.isType (Γ.withTerm A) (A.pathBinder a) l) := by
  have formed : Derivable limits (.isType (Γ.withTerm A) (A.renameTerm Nat.succ) l) := by
    rw [Expr.renameTerm_as_subst A Γ.cubes Nat.succ]
    exact hA.weakenTerm hA hs
  have anchor : Derivable limits (.hasType (Γ.withTerm A) (a.renameTerm Nat.succ) (A.renameTerm Nat.succ)) := by
    rw [Expr.renameTerm_as_subst A Γ.cubes Nat.succ, Expr.renameTerm_as_subst a Γ.cubes Nat.succ]
    exact ha.weakenTerm hA hs
  have endpoint := Derivable.var (Derivable.extendContext hA.checkedContext hA hs) (i := 0) rfl
  exact .idForm formed anchor endpoint

private theorem CheckedTermSubst.compose {limits : UniverseLimits} {Γ : Context}
    {Δ Θ : TyCtx} {τ η : TermSubst}
    (s : CheckedTermSubst limits Γ Δ τ) (t : CheckedTermSubst limits (Γ.retype Δ) Θ η) :
    CheckedTermSubst limits Γ Θ (fun i => (τ i).substTerm Γ.cubes η) where
  target := t.target
  scopeProof _ h := Expr.checkScope_substTerm t.scopeProof (s.scopeProof h)
  imageTyping i A hget := by
    have value := (s.imageTyping i A hget).substTerm t
    change Derivable limits (.hasType (Γ.retype Θ) ((τ i).substTerm Γ.cubes η)
      (((A.renameTerm (fun j => j + (i + 1))).substTerm Γ.cubes τ).substTerm Γ.cubes η)) at value
    rw [Expr.substTerm_comp] at value
    exact value

private theorem Expr.pathBinder_single (A a y : Expr) (Ξ : CubeCtx) :
    (A.pathBinder a).substTerm Ξ (TermSubst.single y) = .id A a y := by
  simp only [Expr.pathBinder, Expr.substTerm, Expr.substTerm_renameTerm, TermSubst.single]
  change Expr.id (A.substTerm Ξ Expr.var) (a.substTerm Ξ Expr.var) y = Expr.id A a y
  rw [Expr.substTerm_id, Expr.substTerm_id]

/-- Substitute a typed endpoint and its path into the two newest variables. -/
theorem CheckedTermSubst.forPath {limits : UniverseLimits} {Γ : Context} {A a y p : Expr} {l : Level}
    (hId : Derivable limits (.isType (Γ.withTerm A) (A.pathBinder a) l))
    (hScope : (A.pathBinder a).checkScope Γ.cubes (Γ.types.length + 1) = true)
    (hy : Derivable limits (.hasType Γ y A)) (hp : Derivable limits (.hasType Γ p (.id A a y)))
    (hsy : y.checkScope Γ.cubes Γ.types.length = true) (hsp : p.checkScope Γ.cubes Γ.types.length = true) :
    CheckedTermSubst limits (Γ.withPath A a) Γ.types (TermSubst.forPath y p) := by
  let endpoint := CheckedTermSubst.single hy hsy
  have formed := hId.substTerm endpoint
  have under := endpoint.liftTerm formed hScope
  erw [Expr.pathBinder_single A a y Γ.cubes] at under
  have steps := under.compose (CheckedTermSubst.single hp hsp)
  have sameArgs :
      (fun i => ((TermSubst.single y).lift i).substTerm Γ.cubes (TermSubst.single p)) =
        TermSubst.forPath y p := by
    funext i
    rcases i with _ | _ | i
    · rfl
    · change (y.renameTerm Nat.succ).substTerm Γ.cubes (TermSubst.single p) = y
      rw [Expr.substTerm_renameTerm]
      exact Expr.substTerm_id _ _
    · rfl
  exact sameArgs ▸ steps

/-- Ordinary β's contractum has the result type of the dependent application. -/
theorem Derivable.piBetaRhs {limits : UniverseLimits} {Γ : Context} {A B body arg : Expr}
    (hbody : Derivable limits (.hasType (Γ.withTerm A) body B))
    (harg : Derivable limits (.hasType Γ arg A))
    (hs : arg.checkScope Γ.cubes Γ.types.length = true) :
    Derivable limits (.hasType Γ (body.substTerm Γ.cubes (TermSubst.single arg))
      (B.substTerm Γ.cubes (TermSubst.single arg))) :=
  hbody.substTerm (CheckedTermSubst.single harg hs)

private theorem Derivable.conversionScopeAux {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) :
    match j with
    | .convType Γ A B | .typeEq Γ A B _ =>
        A.checkScope Γ.cubes Γ.types.length = true ∧ B.checkScope Γ.cubes Γ.types.length = true
    | _ => True := by
  induction h
  case typeRefl _ hs _ => exact ⟨hs, hs⟩
  case piCongr _ _ _ _ _ _ _ _ ihDom ihCod =>
    simp only [Expr.checkScope, Bool.and_eq_true]
    exact ⟨⟨ihDom.1, ihCod.1⟩, ⟨ihDom.2, ihCod.2⟩⟩
  case familyCongr _ _ _ _ _ hsB hsa hsb _ _ _ _ _ =>
    exact ⟨Expr.checkScope_substTerm (TermSubst.single_scoped hsa) hsB,
      Expr.checkScope_substTerm (TermSubst.single_scoped hsb) hsB⟩
  case typeEqStep _ _ _ _ _ ih => exact ih
  case typeEqLift _ _ _ ih => exact ih
  case typeSymm _ ih => exact ⟨ih.2, ih.1⟩
  case typeTrans _ _ ihAB ihBC => exact ⟨ihAB.1, ihBC.2⟩
  case codeCongr _ _ _ hsA hsB _ _ _ => exact ⟨hsA, hsB⟩
  case piTypeCongr _ _ _ _ _ _ _ _ ihDom ihCod
     | sigmaCongr _ _ _ _ _ _ _ _ ihDom ihCod =>
    simp only [Expr.checkScope, Bool.and_eq_true]
    exact ⟨⟨ihDom.1, ihCod.1⟩, ⟨ihDom.2, ihCod.2⟩⟩
  case familyTypeCongr _ _ _ hsB hsa hsb _ _ _ =>
    exact ⟨Expr.checkScope_substTerm (TermSubst.single_scoped hsa) hsB,
      Expr.checkScope_substTerm (TermSubst.single_scoped hsb) hsB⟩
  case shapeCongr _ _ hEq _ _ ihEq =>
    simp only [Expr.checkScope, Bool.and_eq_true]
    have guard := hEq.checkedContext.guardScope
    simp only [Context.withCubeGuard, Context.substCube, List.length_map] at ihEq
    exact ⟨⟨guard, ihEq.1⟩, ⟨guard, ihEq.2⟩⟩
  case idCongr _ _ _ _ _ hsA hsB _ _ _ _ _ => exact ⟨hsA, hsB⟩
  case restrictCongr _ _ _ _ _ _ hsA hsB _ _ _ _ => exact ⟨hsA, hsB⟩
  all_goals trivial

/-- Type conversion checks the scope of both types, including their dependent codomains. -/
theorem Derivable.conversionScope {limits : UniverseLimits} {Γ : Context} {A B : Expr}
    (h : Derivable limits (.convType Γ A B)) :
    A.checkScope Γ.cubes Γ.types.length = true ∧ B.checkScope Γ.cubes Γ.types.length = true :=
  h.conversionScopeAux

/-- Invariant type equality retains the raw scope of both endpoints. -/
theorem Derivable.typeEqScope {limits : UniverseLimits} {Γ : Context} {A B : Expr} {l : Level}
    (h : Derivable limits (.typeEq Γ A B l)) :
    A.checkScope Γ.cubes Γ.types.length = true ∧ B.checkScope Γ.cubes Γ.types.length = true :=
  h.conversionScopeAux

end RzkCore
