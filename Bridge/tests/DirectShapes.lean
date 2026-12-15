import RzkBridge.DirectShapes

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Horizontal RzkBridge.IntervalObstruction
open RzkBridge.Direct.LocalBranches (Geometry)

noncomputable section
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
private abbrev δ := Γ.withFace face
private def flipped := Expr.recOr right y left x

private theorem tel : Telescope (L := L) K δ.types :=
  .extend (.extend (.extend .nil
    (.basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)))
    (.basic ((PrincipalLevel.var (i := 0) (l := .zero) rfl).universeType zero)))
    (.basic ((PrincipalLevel.var (i := 1) (l := .zero) rfl).universeType zero))

private theorem pair {G : Tel μ} {T : RealizedTable μ μ G.1}
    {u v : Section (ordinalSplit μ) T} {p : Points δ G.1}
    (hit : (Shapes.atlas μ).points δ G = some p)
    (i : slot G 1 = some ⟨T, u⟩) (j : slot G 0 = some ⟨T, v⟩) :
    LocalBranches.Rule G T p L A (𝟙 G.1) δ b ∧
    LocalBranches.Rule G T p L A (𝟙 G.1) δ flipped ∧
    LocalBranches.Equality G T p L A (𝟙 G.1) δ b flipped := by
  have ent : TopeEntails δ.cubes δ.topes (.disj left right) := .assume (.head _)
  have ent' : TopeEntails δ.cubes δ.topes (.disj right left) :=
    .disjElim ent (.disjIntroR (.assume (.head _))) (.disjIntroL (.assume (.head _)))
  obtain ⟨c, f⟩ := Shapes.split (G := G) hit ent (𝟙 G.1)
  obtain ⟨d, g⟩ := Shapes.split (G := G) hit ent' (𝟙 G.1)
  have a := first.assumeFace (φ := face) rfl
  have w := second.assumeFace (φ := face) rfl
  have xl := a.assumeFace (φ := left) rfl
  have yr := w.assumeFace (φ := right) rfl
  have z := form.assumeFace (φ := face) rfl
  have empty : TopeEntails δ.cubes ((δ.withFace left).withFace right).topes .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  have empty' : TopeEntails δ.cubes ((δ.withFace right).withFace left).topes .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 0)) (.assume 1))) rfl
  have a₁ : LocalBranches.Rule G T p L A (𝟙 G.1) δ b :=
    .ofConversion z rfl (fun _ _ t => p.ok t) f
      (.var (v := u) (i := 1) xl i) (.var (v := v) (i := 0) yr j)
      (.absurd (xl.assumeFace (φ := right) rfl)
        ((w.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl) empty) ent
  have a₂ : LocalBranches.Rule G T p L A (𝟙 G.1) δ flipped :=
    .ofConversion z rfl (fun _ _ t => p.ok t) g
      (.var (v := v) (i := 0) yr j) (.var (v := u) (i := 1) xl i)
      (.absurd (yr.assumeFace (φ := left) rfl)
        ((a.assumeFace (φ := right) rfl).assumeFace (φ := left) rfl) empty') ent'
  obtain ⟨oa, _, h⟩ := a₁.sound
  have ob := a₂.sound.1
  have parts := LocalBranches.split_named h (LocalBranches.found f)
  refine ⟨a₁, a₂, .cover oa ob (LocalBranches.found f) ?_ ?_ ent⟩
  · have ol := oa.assumeFace (φ := left) rfl
    have bl := ob.assumeFace (φ := left) rfl
    have x₁ := xl.assumeFace (φ := left) rfl
    have l : TopeEntails δ.cubes (δ.withFace left).topes left := .assume (.head _)
    exact .trans (.step ol xl (.left ol x₁ l)) (.symm (.step bl xl (.right bl x₁ l)))
      (Option.isSome_iff_exists.mpr ⟨_, parts.1⟩)
  · have or' := oa.assumeFace (φ := right) rfl
    have br := ob.assumeFace (φ := right) rfl
    have y₁ := yr.assumeFace (φ := right) rfl
    have r : TopeEntails δ.cubes (δ.withFace right).topes right := .assume (.head _)
    exact .trans (.step or' yr (.right or' y₁ r)) (.symm (.step br yr (.left br y₁ r)))
      (Option.isSome_iff_exists.mpr ⟨_, parts.2⟩)

private theorem atSlots {Ξ : CubeCtx} (θ : CubeSubst Ξ δ.cubes)
    {G : Tel μ} {Z : RealizedTable μ μ G.1} {u v : Section (ordinalSplit μ) Z}
    {p : Points δ G.1} {l : Level}
    (e : Formation.telescope (L := L) K hμ (Shapes.base δ.cubes δ.topes) δ.types = some G)
    (src : Form (L := L) K δ.types A l) (t : evaluate (L := L) K hμ δ.types G A = some Z)
    (h : (Shapes.atlas μ).points δ G = some p)
    (i : slot G 1 = some ⟨Z, u⟩) (j : slot G 0 = some ⟨Z, v⟩) :
    let I := Shapes.interpretation (L := L) K hμ
    let old := Judgment.termEq δ b flipped A
    let new := Judgment.termEq (δ.substCube θ) (b.substCube θ) (flipped.substCube θ) (A.substCube θ)
    Derivable L old ∧ I.Valid old ∧ Derivable L new ∧ I.Valid new := by
  obtain ⟨a, w, eq⟩ := pair (G := G) (T := Z) (u := u) (v := v) h i j
  have ty : Telescope (L := L) K δ.types := tel K
  have ok := Shapes.equality (L := L) (Ξ := Ξ) (μ := μ) (γ := δ) (G := G) (H := K) (large := hμ)
    (p := p) (T := Z) (A := A) (l := l) (x := b) (y := flipped)
    ty e src t h a w eq rfl rfl θ
  exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1⟩

private theorem comparison {Ξ : CubeCtx} (θ : CubeSubst Ξ δ.cubes) :
    let I := Shapes.interpretation (L := L) K hμ
    let old := Judgment.termEq δ b flipped A
    let new := Judgment.termEq (δ.substCube θ) (b.substCube θ) (flipped.substCube θ) (A.substCube θ)
    Derivable L old ∧ I.Valid old ∧ Derivable L new ∧ I.Valid new := by
  obtain ⟨G, e, _, _, vars⟩ := (tel K).compute (hμ := hμ) (Shapes.base δ.cubes δ.topes)
  obtain ⟨p, h⟩ := Option.isSome_iff_exists.mp (Shapes.available (γ := δ) e)
  obtain ⟨l, ⟨Z, u⟩, src, ty, i⟩ := vars (i := 1) (A := .var 0) rfl
  obtain ⟨_, ⟨W, v⟩, _, ty', j⟩ := vars (i := 0) (A := .var 1) rfl
  have t : evaluate (L := L) K hμ δ.types G A = some Z := ty
  have t' : evaluate (L := L) K hμ δ.types G A = some W := ty'
  have same := Option.some.inj (t.symm.trans t')
  subst W
  exact atSlots K hμ θ (G := G) (Z := Z) (u := u) (v := v) (p := p) (l := l)
    e src t h i j

-- The point one survives the tope domain and defeats the duplicated left guard.
private def endpoint (m n : Degree) : (Shapes.base δ.cubes δ.topes |>.obj m).obj n :=
  let row : ShapeContexts.Points (horizontalInterval.diagram.obj m.unop.len n.unop.len) δ.cubes :=
    ⟨fun i => match i with
      | 0 => .point (horizontalInterval.one _ _)
      | _+1 => .star, by
        intro i
        cases i
        · exact .point _
        · exact .star⟩
  (Shapes.rows δ.cubes δ.topes m n).symm ⟨row, by
    intro ψ hm
    change ψ ∈ [face] at hm
    simp at hm
    subst ψ
    exact Or.inr rfl⟩

private theorem incomplete :
    LocalBranches.find (Shapes.points δ) (𝟙 _) left left = none := by
  cases h : LocalBranches.find (Shapes.points δ) (𝟙 _) left left with
  | none => rfl
  | some c =>
    let m := zeroDegree
    let z := endpoint m m
    obtain ⟨i, j⟩ := LocalBranches.found h
    have r := (c.covers z).elim (i z).mp (j z).mp
    exact (horizontalInterval.zero_ne_one m.unop.len m.unop.len
      (ShapeContexts.Value.point.inj r).symm).elim

#print axioms comparison
#print axioms incomplete

end
