import RzkBridge.DirectSoundness
import RzkBridge.IntervalObstruction

open CategoryTheory RzkBridge RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Terms RzkBridge.Direct.Restricted
open RzkBridge.IntervalObstruction (L U)

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

private def Γ : Context := { cubes := [], topes := [], types := [(.id, U)] }
private def base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
private def hints : Hints := fun _ _ => none
private def root (G : Tel μ) : Horizontal.Points Γ G.1 where
  row _ := ⟨fun _ => .star, by intro i; exact .star⟩
  ok := by intro _ _ _ _ e; cases e

private def assumed (G : Tel μ) : Horizontal.Points (Γ.withFace .top) G.1 where
  row _ := ⟨fun _ => .star, by intro i; exact .star⟩
  ok := by
    intro _ _ _ t h
    change t ∈ [Tope.top] at h
    simp at h
    subst t
    trivial

private def total (C : BisimplicialSet.{0}) : Horizontal.Cover C where
  U := C
  V := C
  W := C
  i := 𝟙 C
  j := 𝟙 C
  l := 𝟙 C
  r := 𝟙 C
  left := inferInstance
  right := inferInstance
  meet := IsPullback.of_horiz_isIso ⟨rfl⟩
  covers := by intro m n x; exact .inl ⟨⟨x, rfl⟩⟩

private def atlas : Horizontal.Atlas μ where
  points δ G := if e : Γ = δ then some (e ▸ root G)
    else if h : Γ.withFace .top = δ then some (h ▸ assumed G) else none
  covers _ G _ _ := some (total G.1)

private def whole (G : Tel μ) : Cut atlas Γ G .top where
  F := G
  i := 𝟙 _
  mono := inferInstance
  horizontal := by intro _ _ _ _ y _; exact ⟨⟨y, rfl⟩⟩
  slots := Renames.refl G
  points := root G
  source := by simp [atlas]
  names := by intro _ _ x; exact ⟨fun _ => trivial, fun _ => ⟨⟨x, rfl⟩⟩⟩
  target := by
    have e : Γ ≠ Γ.withFace .top := by decide
    exact ⟨assumed G, by simp [atlas, e], by intro _ _ _; rfl⟩

private def faces : Faces (atlas (μ := μ)) := fun δ G φ =>
  if e : Γ = δ then
    if h : Tope.top = φ then some (e ▸ h ▸ whole G) else none
  else none

private def R := Expr.restrict U .top (.var 0)
private abbrev one : Level := .succ .zero

private theorem univ (Δ : TyCtx) : Form (L := L) K Δ U one :=
  .basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)

private theorem rule : Rule (L := L) K hμ hints faces base Γ U .top (.var 0) one := by
  refine ⟨.extend .nil (univ K []), rfl, rfl, univ K _, .term (.var (A := U) (i := 0) rfl), ?_⟩
  intro G e
  exact ⟨whole G, by simp [faces], e⟩

example :
    let J := Restricted.model (L := L) K hμ hints faces base
    let a := Judgment.isType Γ R one
    let b := Judgment.subType Γ R U (.lam R (.var 0))
    (Derivable L a ∧ J.Valid a) ∧ (Derivable L b ∧ J.Valid b) :=
  (rule K hμ).sound

-- Dropping the named inclusion keeps the raw derivation but loses formation.
example : Derivable L (.isType Γ R one) ∧
    ¬ (Restricted.model (L := L) K hμ hints (atlas := atlas)
      (fun _ _ _ => none) base).Valid (.isType Γ R one) := by
  refine ⟨(rule K hμ).sound.1.1, ?_⟩
  rintro ⟨G, _, X, t, _⟩
  change none = some X at t
  cases t

-- Re-run the constructor, including the variable lookup on the face,
-- along any map into the original horizontal base.
example {D : BisimplicialSet.{0}} (g : D ⟶ HorizontalEnds.H) :
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1) (o : Output G),
      telescope (L := L) K hμ HorizontalEnds.H Γ.types = some G ∧
      telescope (L := L) K hμ D Γ.types = some F ∧
      build (L := L) K hμ hints faces base Γ G U .top (.var 0) = some o ∧
      build (L := L) K hμ hints faces (fun _ _ => D) Γ F U .top (.var 0) =
        some (o.reindex (F := F) τ) := by
  obtain ⟨G, F, τ, _, _, e, f, _, _, _, ren, m⟩ :=
    (rule K hμ).tel.change (hμ := hμ) g
  have pb : IsPullback τ (𝟙 _) (𝟙 _) τ :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
  have h : Compatible hints hints (Γ.withFace .top) Γ.types Expr.var atlas atlas G F τ (.var 0) :=
    by trivial
  obtain ⟨o, a, b⟩ := (rule K hμ).action (Δ := Γ.types) (F := F) (τ := τ)
    (faces' := faces) (base' := fun _ _ => D) (c := whole G) (d := whole F) (k := τ)
    e (by simp [faces]) (by change faces Γ F .top = some (whole F); simp [faces]) f pb m m
    (Images.renaming ren) h
  exact ⟨G, F, τ, o, e, f, a, b⟩

private def paste := Expr.recOr .top (.var 0) .top (.var 0)
private def restricted := Expr.restrict U .top paste

-- A covered prescription is evaluated at the face telescope before
-- forming either the constrained table or the forgetful map.
private theorem covered :
    Rule (L := L) K hμ hints faces base Γ U .top paste one := by
  have v : Typing (L := L) K hints Γ.cubes Γ.types (.var 0) U :=
    .var (A := U) (i := 0) rfl
  have d : Horizontal.Rule (L := L) K hints (Γ.withFace .top) .top .top
      (.var 0) (.var 0) U one :=
    ⟨(rule K hμ).tel, rfl, univ K _, v, v, rfl, rfl, .disjIntroL .topIntro⟩
  refine ⟨(rule K hμ).tel, rfl, rfl, univ K _, .paste d ?_, (rule K hμ).placed⟩
  intro G _
  refine ⟨total G.1, Horizontal.select_of rfl ?_, .equal (.refl v)⟩
  have n : Horizontal.Names (assumed G) .top (𝟙 G.1) := by
    intro _ _ y
    exact ⟨fun _ => trivial, fun _ => ⟨⟨y, rfl⟩⟩⟩
  have e : Γ ≠ Γ.withFace .top := by decide
  exact ⟨assumed G, by simp [atlas, e], n, n⟩

example :
    let J := Restricted.model (L := L) K hμ hints faces base
    J.Valid (.isType Γ restricted one) ∧
      J.Valid (.subType Γ restricted U (.lam restricted (.var 0))) :=
  ⟨(covered K hμ).sound.1.2, (covered K hμ).sound.2.2⟩

open RzkBridge.Direct.Restricted.Extension

private def δ (a : Expr) := extended Γ U .top a

private theorem test_cast {a : Expr}
    (r : Rule (L := L) K hμ hints faces base Γ U .top a one)
    (e : (Expr.restrict U .top a).checkScope Γ.cubes Γ.types.length = true) :
    ∃ Q : Program μ,
      let J := interpret L K Q
      let t := Judgment.hasType (δ a) (castVar U .top a) U
      let b := Judgment.convTerm ((δ a).withFace .top) (castVar U .top a) (weak a) U
      (Derivable L t ∧ J.Valid t) ∧ (Derivable L b ∧ J.Valid b) := by
  obtain ⟨_, c, X, v, _, _, _, _, x, y, _⟩ := Extension.sound r e
  exact ⟨Extension.program (L := L) K hμ hints c X v U a, x, y⟩

-- A weakened variable must be read from slot 1 of the face extension.
example : ∃ Q : Program μ, (interpret L K Q).Valid
    (.convTerm ((δ (.var 0)).withFace .top) (castVar U .top (.var 0)) (.var 1) U) := by
  obtain ⟨Q, _, _, valid⟩ := test_cast K hμ (rule K hμ) rfl
  exact ⟨Q, valid⟩

-- A weakened paste is recomputed from the old face entries.
example : ∃ Q : Program μ, (interpret L K Q).Valid
    (.convTerm ((δ paste).withFace .top) (castVar U .top paste)
      (.recOr .top (.var 1) .top (.var 1)) U) := by
  obtain ⟨Q, _, _, valid⟩ := test_cast K hμ (covered K hμ) rfl
  exact ⟨Q, valid⟩

-- Using the old code slot as the constrained variable cannot pass.
example :
    let wrong := Expr.coerce (.lam (weak restricted) (.var 0)) U (.var 1)
    ∃ Q : Program μ,
      (interpret L K Q).Valid (.hasType (δ paste) (castVar U .top paste) U) ∧
      ¬ (interpret L K Q).Valid (.hasType (δ paste) wrong U) := by
  obtain ⟨_, c, X, v, _, _, _, _, ⟨_, good⟩, _⟩ :=
    Extension.sound (covered K hμ) rfl
  let Q := Extension.program (L := L) K hμ hints c X v U paste
  refine ⟨Q, good, ?_⟩
  obtain ⟨F, ok, _⟩ := good
  have found : Q (δ paste) = some ⟨_, (original c X v).ops (L := L) K hμ hints U paste⟩ := by
    simp [Q, δ, Extension.program]
  have eq : F = (original c X v).F := Option.some.inj
    (ok.1.symm.trans (congrArg (Option.map Sigma.fst) found))
  subst F
  have s : Selected L Q (δ paste) ((original c X v).ops (L := L) K hμ hints U paste) :=
    ⟨found, ok.2.1, ok.2.2⟩
  exact s.reject ((original c X v).read_type U paste) (by trivial) rfl

private def before : World μ L := ⟨K, hμ, hints, atlas, faces, base, fun _ => none⟩

-- One common model validates the old formation and its variable
-- extension. The whole old interpretation survives this addition.
example : ∃ J : PartialInterpretation (ordinary μ) L,
    (∀ j, (before K hμ).model.Valid j → J.Valid j) ∧
    J.Valid (.isType Γ restricted one) ∧
    J.Valid (.hasType (δ paste) (castVar U .top paste) U) ∧
    J.Valid (.convTerm ((δ paste).withFace .top) (castVar U .top paste) (weak paste) U) := by
  obtain ⟨_, c, X, v, _, keep, form, _, _, _, app, eq⟩ :=
    World.install (W := before K hμ) (A := U) (ctx := Γ) (φ := .top) (a := paste)
      (l := one) (covered K hμ) rfl rfl rfl rfl
  exact ⟨((before K hμ).add (Extension.program (L := L) K hμ hints c X v U paste)).model,
    keep, form, app, eq⟩


-- From a covered derivation in the old face, through formation and
-- forgetting to the generic restricted variable and its comparison.
example :
    ∃ J : World μ L,
      (∀ j, (before K hμ).model.Valid j → J.model.Valid j) ∧
      J.model.Valid (.hasType (δ paste) (castVar U .top paste) U) ∧
      J.model.Valid (.convTerm ((δ paste).withFace .top) (castVar U .top paste) (weak paste) U) ∧
      Tests.ExtendedLaw J Γ U .top paste := by
  have d := Direct.Derivation.ofRule (W := before K hμ) (ctx := Γ) (l := one)
    (A := U) (a := paste) (φ := .top) (covered K hμ) rfl rfl
  obtain ⟨Q, h, t, b⟩ := d.extend rfl rfl rfl
  obtain ⟨_, valid, _, ⟨_, law, _⟩, _⟩ := b.sound
  exact ⟨_, h, t.sound.2.1, valid, law⟩

-- The old face must still use the generic evaluator for
-- the restriction premise. An occupied key disables generic dispatch.
example (Q : Program μ) (hit : (Q (Γ.withFace .top)).isSome) :
    ¬ Derivation { before K hμ with charts := Q } (.restrict Γ U .top paste one) := by
  intro d
  obtain ⟨_, _, _, _, _, _, oldFace, _⟩ := d.sound
  have free : Q (Γ.withFace .top) = none := oldFace.2.2.1
  rw [free] at hit
  cases hit

-- A missing face keeps the ordinary context and raw judgment but
-- blocks this same formation rule.
example :
    let J := { before K hμ with faces := fun _ _ _ => none }
    Derivation J (.context Γ) ∧ Derivable L (.isType Γ R one) ∧
      ¬ Derivation J (.restrict Γ U .top (.var 0) one) := by
  intro J
  refine ⟨.context (rule K hμ).tel rfl rfl, (rule K hμ).sound.1.1, ?_⟩
  intro d
  obtain ⟨G, _, X, t, _⟩ := d.sound.2.1
  change none = some X at t
  cases t

end

open CategoryTheory RzkBridge RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.IntervalCoercion

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

local notation "W" => World.bounded K hμ pointContext
local notation "I" => World.model (W)

-- The same world reads the restricted variable, its boundary
-- conversion, and the unrelated nonconstant dependent application.
example :
    (I).Valid (.hasType Γz cz Az) ∧
    (I).Valid (.convTerm Direct.Interval.onFace cz bz Az) ∧
    (I).Valid (.hasType PointedSyntax.Γ PointedSyntax.applied PointedSyntax.B) ∧
    (I).Valid (.convTerm PointedSyntax.Γ PointedSyntax.applied PointedSyntax.d PointedSyntax.B) :=
  ⟨(World.at_full K hμ pointContext rfl).mpr (Direct.Interval.pair_valid K).1.2,
    (World.at_face K hμ pointContext rfl).mpr (Direct.Interval.pair_valid K).2.2,
    (World.at_pointed K hμ pointContext rfl).mpr (Direct.Pointed.pair_valid K hμ pointContext).1.2,
    (World.at_pointed K hμ pointContext rfl).mpr (Direct.Pointed.pair_valid K hμ pointContext).2.2⟩

example : ¬ (I).Valid (.hasType Γz bz Az) :=
  fun e => Direct.Interval.no_ambient_recOr K ((World.at_full K hμ pointContext rfl).mp e)

example : (I).Valid (.hasType Direct.Interval.onFace bz Az) :=
  (World.at_face K hμ pointContext rfl).mpr (Direct.Interval.prescribed K)

example : ¬ (I).Valid (.hasType PointedSyntax.Γ
    (.app (.lam PointedSyntax.A PointedSyntax.B) PointedSyntax.z) PointedSyntax.B) := by
  intro e
  apply Application.reject_first hμ (PointedDomain.X K hμ pointContext)
    (PointedDomain.Y K hμ pointContext) (PointedDomain.body K hμ pointContext) K
  exact (World.at_pointed K hμ pointContext rfl).mp e


end
