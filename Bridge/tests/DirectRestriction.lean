import RzkBridge.DirectRestriction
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

end
