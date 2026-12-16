import RzkBridge.DirectRestrictionIntro

/-!
# Agreement with a selected arm of a boundary paste

A tope entailed on the named cut determines a branch of the actual pasted
prescription. The ambient head is still read in the underlying display.
-/

open RzkCore
open Semantics hiding BisimplicialSet

namespace RzkBridge.Direct.Restricted

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {hints : Hints} {atlas : Horizontal.Atlas μ}
    {base : CubeCtx → TopeCtx → LeanFormalizations.CompleteSegalSpaces.BisimplicialSet.{u}}
    {ctx : Context} {G : Tel μ} {φ α β : Tope} {A x y t : Expr} {l : Level} {i : Nat}
    {c : Cut atlas ctx G φ} {X : RealizedTable μ μ G.1}
    {v : Section (ordinalSplit μ) (X.reindex c.i)}
    {s : Section (ordinalSplit μ) X}

private abbrev P := ordinalComprehension μ

private theorem readOfPasteBeta
    (env : telescope H large (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (ty : evaluate H large ctx.types c.F A = some (X.reindex c.i))
    (read : run H large hints ctx.types c.F t = some ⟨X.reindex c.i, v⟩)
    (beta : (Horizontal.model H large hints atlas base).Valid
      (.convTerm (ctx.withFace φ) (.recOr α x β y) t A)) :
    boundary H large hints atlas (ctx.withFace φ) c.F (X.reindex c.i)
      (.recOr α x β y) = some v := by
  obtain ⟨F, ready, Y, typeRead, w, paste, arm⟩ := beta
  have env' : telescope H large (base ctx.cubes (φ :: ctx.topes)) ctx.types = some F := ready.1
  have same := Option.some.inj (env'.symm.trans env)
  subst F
  have ty' : evaluate H large ctx.types c.F A = some Y := typeRead
  have same := Option.some.inj (ty'.symm.trans ty)
  subst Y
  have comp : Computes H large hints ctx.types c.F t A ⟨X.reindex c.i, v⟩ := ⟨ty, read⟩
  have denotes : (Horizontal.model H large hints atlas base).TermDenotes (ctx.withFace φ)
      c.F (X.reindex c.i) t v := by
    have ordinary := comp.denotes (base := base) (ctx := ctx.withFace φ)
    cases t <;> try exact ordinary
    case recOr => cases read
  have same := (Horizontal.model H large hints atlas base).termDenotes_unique arm denotes
  subst w
  exact paste

/-- On the actual cut, checking the left arm gives both the raw equality
and the result of evaluating the whole pasted prescription. -/
theorem pasteReadLeft
    (rule : Horizontal.Rule H hints (ctx.withFace φ) α β x y A l)
    (placed : Horizontal.Placed H large hints atlas (base ctx.cubes (φ :: ctx.topes))
      (ctx.withFace φ) α β x y A)
    (entails : TopeEntails ctx.cubes (φ :: ctx.topes) α)
    (env : telescope H large (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (ty : evaluate H large ctx.types c.F A = some (X.reindex c.i))
    (read : run H large hints ctx.types c.F x = some ⟨X.reindex c.i, v⟩) :
    Derivable L (.termEq (ctx.withFace φ) x (.recOr α x β y) A) ∧
      boundary H large hints atlas (ctx.withFace φ) c.F (X.reindex c.i)
        (.recOr α x β y) = some v := by
  have beta := rule.betaLeft (base := base) placed entails
  have typed := rule.left.erase (rule.tel.checked rfl rule.faces) rfl rfl
  exact ⟨.termSymm (.termEqStep (rule.sound (base := base) placed).1 typed beta.1),
    readOfPasteBeta env ty read beta.2⟩

/-- On the actual cut, checking the right arm gives both the raw equality
and the result of evaluating the whole pasted prescription. -/
theorem pasteReadRight
    (rule : Horizontal.Rule H hints (ctx.withFace φ) α β x y A l)
    (placed : Horizontal.Placed H large hints atlas (base ctx.cubes (φ :: ctx.topes))
      (ctx.withFace φ) α β x y A)
    (entails : TopeEntails ctx.cubes (φ :: ctx.topes) β)
    (env : telescope H large (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (ty : evaluate H large ctx.types c.F A = some (X.reindex c.i))
    (read : run H large hints ctx.types c.F y = some ⟨X.reindex c.i, v⟩) :
    Derivable L (.termEq (ctx.withFace φ) y (.recOr α x β y) A) ∧
      boundary H large hints atlas (ctx.withFace φ) c.F (X.reindex c.i)
        (.recOr α x β y) = some v := by
  have beta := rule.betaRight (base := base) placed entails
  have typed := rule.right.erase (rule.tel.checked rfl rule.faces) rfl rfl
  exact ⟨.termSymm (.termEqStep (rule.sound (base := base) placed).1 typed beta.1),
    readOfPasteBeta env ty read beta.2⟩

/-- The ambient variable supplies the leaf when the named cut entails its
arm. The emitted agreement keeps the actual pasted read. -/
theorem FaceAgreement.pasteLeft
    (rule : Horizontal.Rule H hints (ctx.withFace φ) α β (.var i) y A l)
    (placed : Horizontal.Placed H large hints atlas (base ctx.cubes (φ :: ctx.topes))
      (ctx.withFace φ) α β (.var i) y A)
    (entails : TopeEntails ctx.cubes (φ :: ctx.topes) α)
    (env : telescope H large (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (ty : evaluate H large ctx.types c.F A = some (X.reindex c.i))
    (lookup : slot G i = some ⟨X, s⟩) :
    FaceAgreement H large hints c X i (.recOr α (.var i) β y) A
      (P.reindex c.i s) (P.reindex c.i s) := by
  have read := Cut.var_on_face (c := c) lookup
  obtain ⟨checked, prescribed⟩ := pasteReadLeft rule placed entails env ty read
  exact ⟨.inr checked, read, prescribed, rfl⟩

/-- The other arm supplies the leaf when its guard is entailed on the cut. -/
theorem FaceAgreement.pasteRight
    (rule : Horizontal.Rule H hints (ctx.withFace φ) α β x (.var i) A l)
    (placed : Horizontal.Placed H large hints atlas (base ctx.cubes (φ :: ctx.topes))
      (ctx.withFace φ) α β x (.var i) A)
    (entails : TopeEntails ctx.cubes (φ :: ctx.topes) β)
    (env : telescope H large (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (ty : evaluate H large ctx.types c.F A = some (X.reindex c.i))
    (lookup : slot G i = some ⟨X, s⟩) :
    FaceAgreement H large hints c X i (.recOr α x β (.var i)) A
      (P.reindex c.i s) (P.reindex c.i s) := by
  have read := Cut.var_on_face (c := c) lookup
  obtain ⟨checked, prescribed⟩ := pasteReadRight rule placed entails env ty read
  exact ⟨.inr checked, read, prescribed, rfl⟩

end
end RzkBridge.Direct.Restricted
