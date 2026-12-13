import RzkCore.Conversion

/-!
# Height monotonicity of bounded derivations

The universe arity and valuation are fixed. Increasing the height preserves
every judgment, and classifiers in formation and invariant type equality lie
in the original stack.
-/

namespace RzkCore

private theorem UniverseLimits.Allows.raiseHeight {L : UniverseLimits} {l : Level} {k : Nat}
    (hl : L.Allows l) (h : L.height ≤ k) : ({L with height := k} : UniverseLimits).Allows l :=
  ⟨hl.1, Nat.lt_of_lt_of_le hl.2 h⟩

private theorem UniverseType.raiseHeight {L : UniverseLimits} {Γ : TyCtx} {A : Expr} {l : Level}
    {k : Nat} (d : UniverseType L Γ A l) (h : L.height ≤ k) :
    UniverseType {L with height := k} Γ A l := by
  obtain ⟨p, hp, hprincipal, hl, hle⟩ := d
  exact ⟨p, hp, hprincipal.raiseHeight h, hl.raiseHeight h, hle⟩

private theorem CheckedTelescope.raiseHeight {L : UniverseLimits} {Γ : TyCtx} {k : Nat}
    (d : CheckedTelescope L Γ) (h : L.height ≤ k) :
    CheckedTelescope {L with height := k} Γ := by
  induction d with
  | nil => exact .nil
  | cons _ dA ih => exact .cons ih (dA.raiseHeight h)

/-- A derivation is still valid at a greater height with the same arity and valuation. -/
theorem Derivable.raiseHeight {L : UniverseLimits} {j : Judgment} (d : Derivable L j)
    {k : Nat} (h : L.height ≤ k) : Derivable {L with height := k} j := by
  induction d with
  | boundedContext hs dΓ => exact .boundedContext hs (dΓ.raiseHeight h)
  | extendContext _ _ hs ihΓ ihA => exact .extendContext ihΓ ihA hs
  | typeForm _ dA ihΓ => exact .typeForm ihΓ (dA.raiseHeight h)
  | universeMember _ dA ihΓ => exact .universeMember ihΓ (dA.raiseHeight h)
  | typeLift _ hl hle ih => exact .typeLift ih (hl.raiseHeight h) hle
  | typeOfMember _ hl ih => exact .typeOfMember ih (hl.raiseHeight h)
  | memberOfType _ ih => exact .memberOfType ih
  | memberLift _ hl hle ih => exact .memberLift ih (hl.raiseHeight h) hle
  | var _ hget ih => exact .var ih hget
  | piForm _ _ hl ihA ihB => exact .piForm ihA ihB (hl.raiseHeight h)
  | piLam _ _ _ ihA ihB ihbody => exact .piLam ihA ihB ihbody
  | piApp _ _ ihf iharg => exact .piApp ihf iharg
  | typeRefl _ hs ih => exact .typeRefl ih hs
  | termRefl _ ih => exact .termRefl ih
  | piCongr _ _ _ _ _ ihA ihLeft ihRight ihDomain ihFamily =>
      exact .piCongr ihA ihLeft ihRight ihDomain ihFamily
  | piBeta _ _ _ _ hs ihA ihB ihbody iharg => exact .piBeta ihA ihB ihbody iharg hs
  | sigmaForm _ _ hl ihA ihB => exact .sigmaForm ihA ihB (hl.raiseHeight h)
  | sigmaPair _ _ _ _ ihA ihB iha ihb => exact .sigmaPair ihA ihB iha ihb
  | sigmaFst _ ih => exact .sigmaFst ih
  | sigmaSnd _ ih => exact .sigmaSnd ih
  | sigmaFstBeta _ _ ihp iha => exact .sigmaFstBeta ihp iha
  | familyCongr _ _ _ _ _ hsB hsa hsb ihA ihB iha ihb ihEq =>
      exact .familyCongr ihA ihB iha ihb ihEq hsB hsa hsb
  | sigmaSndConvert _ _ _ ihb ihB ihEq => exact .sigmaSndConvert ihb ihB ihEq
  | sigmaSndBeta _ _ ihp ihb => exact .sigmaSndBeta ihp ihb
  | shapeForm _ _ ihΓ ihA => exact .shapeForm ihΓ ihA
  | shapeLam _ _ _ ihΓ ihA ihbody => exact .shapeLam ihΓ ihA ihbody
  | shapeApp sorted _ hguard ihf => exact .shapeApp sorted ihf hguard
  | shapeBeta sorted _ _ _ hguard ihΓ ihA ihbody => exact .shapeBeta sorted ihΓ ihA ihbody hguard
  | subRefl _ ih => exact .subRefl ih
  | restrictForget _ ih => exact .restrictForget ih
  | restrictForm _ _ ihA iha => exact .restrictForm ihA iha
  | restrictIntro _ _ _ ihR iht ihEq => exact .restrictIntro ihR iht ihEq
  | coerceApp _ _ _ ihc ihB iht => exact .coerceApp ihc ihB iht
  | restrictBoundary _ _ _ hφ ihA iha iht => exact .restrictBoundary ihA iha iht hφ
  | unitForm _ hl ih => exact .unitForm ih (hl.raiseHeight h)
  | unitIntro _ hl ih => exact .unitIntro ih (hl.raiseHeight h)
  | unitEta _ ih => exact .unitEta ih
  | recBot _ hbot ih => exact .recBot ih hbot
  | termEqOfBot _ _ hbot iha ihb => exact .termEqOfBot iha ihb hbot
  | recOr _ _ _ _ hcover ihA iha ihb ihEq => exact .recOr ihA iha ihb ihEq hcover
  | recOrBetaLeft _ _ hφ iht iha => exact .recOrBetaLeft iht iha hφ
  | recOrBetaRight _ _ hψ iht ihb => exact .recOrBetaRight iht ihb hψ
  | idForm _ _ _ ihA iha ihy => exact .idForm ihA iha ihy
  | idRefl _ _ ihA iha => exact .idRefl ihA iha
  | idElim _ _ _ _ _ _ _ ihA iha ihPath ihB ihd ihy ihp =>
      exact .idElim ihA iha ihPath ihB ihd ihy ihp
  | idBeta _ _ _ _ _ ihA iha ihPath ihB ihd => exact .idBeta ihA iha ihPath ihB ihd
  | typeEqStep _ _ _ ihA ihB ihEq => exact .typeEqStep ihA ihB ihEq
  | termEqStep _ _ _ iha ihb ihEq => exact .termEqStep iha ihb ihEq
  | typeSymm _ ih => exact .typeSymm ih
  | typeTrans _ _ ihLeft ihRight => exact .typeTrans ihLeft ihRight
  | termSymm _ ih => exact .termSymm ih
  | termTrans _ _ ihLeft ihRight => exact .termTrans ihLeft ihRight
  | codeCongr _ _ _ hsA hsB ihA ihB ihEq => exact .codeCongr ihA ihB ihEq hsA hsB
  | typeEqCodes _ ih => exact .typeEqCodes ih
  | typeEqLift _ hl hle ih => exact .typeEqLift ih (hl.raiseHeight h) hle
  | piTypeCongr _ _ _ _ _ ihA ihLeft ihRight ihDomain ihFamily =>
      exact .piTypeCongr ihA ihLeft ihRight ihDomain ihFamily
  | sigmaCongr _ _ _ _ _ ihA ihLeft ihRight ihDomain ihFamily =>
      exact .sigmaCongr ihA ihLeft ihRight ihDomain ihFamily
  | familyTypeCongr _ _ _ hsB hsa hsb ihA ihB ihEq =>
      exact .familyTypeCongr ihA ihB ihEq hsB hsa hsb
  | shapeCongr _ _ _ ihLeft ihRight ihEq => exact .shapeCongr ihLeft ihRight ihEq
  | idCongr _ _ _ _ _ hsLeft hsRight ihLeft ihRight ihType iha ihb =>
      exact .idCongr ihLeft ihRight ihType iha ihb hsLeft hsRight
  | reflCongr _ _ _ ihLeft ihRight ihEq => exact .reflCongr ihLeft ihRight ihEq
  | idElimCongr _ _ _ _ _ ihLeft ihRight ihd ihy ihp =>
      exact .idElimCongr ihLeft ihRight ihd ihy ihp
  | restrictCongr _ _ _ _ hForward hBack hsLeft hsRight ihLeft ihRight ihType ihEq =>
      exact .restrictCongr ihLeft ihRight ihType ihEq hForward hBack hsLeft hsRight
  | lamCongr _ _ _ ihA ihB ihEq => exact .lamCongr ihA ihB ihEq
  | pairCongr _ _ _ _ ihLeft ihRight ihFirst ihSecond =>
      exact .pairCongr ihLeft ihRight ihFirst ihSecond
  | fstCongr _ ih => exact .fstCongr ih
  | sndCongr _ _ same ihp ihEq => exact .sndCongr ihp ihEq same
  | appCongrAt _ _ _ same ihf iha ihEq => exact .appCongrAt ihf iha ihEq same
  | appCongr _ _ ihf iha => exact .appCongr ihf iha
  | sigmaEta _ _ _ ihA ihB ihp => exact .sigmaEta ihA ihB ihp
  | piEta _ _ _ _ _ ihA ihB ihf ihg ihEq => exact .piEta ihA ihB ihf ihg ihEq
  | shapeEta _ _ _ _ ihA ihf ihg ihEq => exact .shapeEta ihA ihf ihg ihEq
  | shapeAppCongr sorted _ hφ ih => exact .shapeAppCongr sorted ih hφ
  | shapeAppCongrAt left right level hs _ hleft hright heq same _ ihf ihEq =>
      exact .shapeAppCongrAt left right level hs ihf hleft hright heq same ihEq
  | forgetCongr _ _ _ ihA ihR ihEq => exact .forgetCongr ihA ihR ihEq
  | forgetIntro _ _ _ _ ihA ihR iht ihAmbient => exact .forgetIntro ihA ihR iht ihAmbient
  | restrictExt _ _ _ _ _ ihA ihR iht ihu ihEq => exact .restrictExt ihA ihR iht ihu ihEq
  | castCongr _ _ ihType ihTerm => exact .castCongr ihType ihTerm
  | termCover _ _ _ _ hcover iha ihb ihLeft ihRight =>
      exact .termCover iha ihb ihLeft ihRight hcover
  | subConv _ ih => exact .subConv ih
  | transport _ _ hs iha ihEq => exact .transport iha ihEq hs
  | restrictIntroEq _ _ _ ihR iht ihEq => exact .restrictIntroEq ihR iht ihEq
  | recOrEq _ _ _ _ hcover ihA iha ihb ihEq => exact .recOrEq ihA iha ihb ihEq hcover

private theorem Derivable.formationClassifierAllows {L : UniverseLimits} {j : Judgment}
    (d : Derivable L j) :
    (match j with
     | .isType _ _ l => L.Allows l
     | _ => True) := by
  induction d
  case typeForm _ h _ =>
    obtain ⟨_, _, _, hl, _⟩ := h
    exact hl
  case typeLift _ hl _ _ => exact hl
  case typeOfMember _ hl _ => exact hl
  case piForm _ _ hl _ _ => exact hl
  case sigmaForm _ _ hl _ _ => exact hl
  case shapeForm _ _ _ ihA => exact ihA
  case restrictForm _ _ ihA _ => exact ihA
  case unitForm _ hl _ => exact hl
  case idForm _ _ _ ihA _ _ => exact ihA
  all_goals exact True.intro

/-- The classifier of a derivable type formation is scoped and lies below the height. -/
theorem Derivable.formationAllows {L : UniverseLimits} {Γ : Context} {A : Expr} {l : Level}
    (d : Derivable L (.isType Γ A l)) : L.Allows l :=
  d.formationClassifierAllows

/-- The common classifier of a derivable invariant type equality lies in the stack. -/
theorem Derivable.typeEqAllows {L : UniverseLimits} {Γ : Context} {A B : Expr} {l : Level}
    (d : Derivable L (.typeEq Γ A B l)) : L.Allows l :=
  d.typeEqFormed.1.formationAllows

end RzkCore
