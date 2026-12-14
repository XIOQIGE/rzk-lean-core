import RzkBridge.DirectActions
import RzkBridge.IntervalObstruction

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Terms RzkBridge.IntervalObstruction

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

private def base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
private abbrev one : Level := .succ .zero
private def labelsAt : Hints := fun Δ _ =>
  some (.var (Δ.length - 1), .var Δ.length)

local notation "Formed" => Form (L := L) K
local notation "Typed" => Typing (L := L) K labelsAt Γ.cubes
local notation "Eqn" => Comparison (L := L) K labelsAt Γ.cubes
local notation "I" => Terms.model (L := L) K hμ labelsAt base

private theorem univ_form (Δ : TyCtx) : Formed Δ U one :=
  .basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)

private theorem code {Δ : TyCtx} (i : ℕ) (e : Δ[i]? = some (.id, U)) :
    Formed Δ (.var i) .zero :=
  .basic ((PrincipalLevel.var e).universeType zero)

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil (univ_form K [])) (code K 0 rfl)) (code K 1 rfl)

private theorem typed_x : Typed Γ.types x A := .var (A := .var 0) (i := 1) rfl
private theorem typed_y : Typed Γ.types y A := .var (A := .var 1) (i := 0) rfl

private def shortId := Expr.lam A (.var 0)
private def body := Expr.app (.lam (.var 3) (.var 0)) (.var 0)
private def longId := Expr.lam A body
private abbrev Δ := (Modality.id, A) :: Γ.types
private abbrev Θ := (Modality.id, Expr.var 3) :: Δ

private theorem body_typed : Typed Δ body (.var 3) :=
  .app (code K 3 rfl) (code K 4 rfl)
    (.lam (code K 3 rfl) (code K 4 rfl) (.var (A := .var 3) (i := 0) rfl))
    (.var (A := A) (i := 0) rfl) (by intro l e; cases e) rfl

private theorem one_step : Eqn Δ body (.var 0) (.var 3) :=
  .piBeta (code K 3 rfl) (code K 4 rfl) (.var (A := .var 3) (i := 0) rfl)
    (.var (A := A) (i := 0) rfl) rfl (by intro l e; cases e) rfl
    (by intro _ _ _; trivial) (by trivial)

private def world : World μ L where
  H := K
  large := hμ
  hints := labelsAt
  atlas := ⟨fun _ _ => none, fun _ _ _ _ => none⟩
  faces _ _ _ := none
  base := base
  charts _ := none

private theorem two_steps : Eqn Δ longId.atTermVar (.var 0) (.var 3) := by
  let shifted := Expr.app (.lam (.var 4) (.var 0)) (.var 0)
  have d : Typed Θ shifted (.var 4) :=
    .app (code K 4 rfl) (code K 5 rfl)
      (.lam (code K 4 rfl) (code K 5 rfl) (.var (A := .var 4) (i := 0) rfl))
      (.var (A := .var 3) (i := 0) rfl) (by intro l e; cases e) rfl
  have h : Aligned labelsAt labelsAt Γ.cubes Θ Δ (.single (.var 0)) shifted := by
    refine ⟨?_, ?_, by trivial⟩
    · intro X Y e
      change some (Expr.var 4, Expr.var 5) = some (X, Y) at e
      cases e
      rfl
    · simp [Aligned]
  exact .trans (.piBeta (code K 3 rfl) (code K 4 rfl) d
    (.var (A := A) (i := 0) rfl) rfl (by intro l e; cases e) rfl
    (by intro _ _ _; trivial) h) (one_step K)

-- The functions have different syntax. Their applications agree by
-- one and two β steps, respectively, in the extended telescope.
private theorem expanded : Eqn Γ.types shortId longId (.pi A (.var 3)) := by
  have h : GenericHints labelsAt Γ.cubes Γ.types A (.var 3) longId := by
    refine ⟨?_, rfl⟩
    unfold longId body
    rw [Aligned, Aligned]
    refine ⟨?_, ?_, by trivial⟩
    · intro X Y e
      change some (Expr.var 3, Expr.var 4) = some (X, Y) at e
      cases e
      rfl
    · simp [Aligned]
  have cmp : Eqn Γ.types shortId longId (.pi A (.var 3)) :=
    .piEta (code K 2 rfl) (code K 3 rfl)
      (.lam (code K 2 rfl) (code K 3 rfl) (.var (A := A) (i := 0) rfl))
      (.lam (code K 2 rfl) (code K 3 rfl) (body_typed K))
      ⟨by simp [Aligned, shortId], rfl⟩ h (.trans (one_step K) (.symm (two_steps K)))
  exact cmp

example : Derivable L (.termEq Γ shortId longId (.pi A (.var 3))) ∧
    (I).Valid (.termEq Γ shortId longId (.pi A (.var 3))) :=
  (expanded K).sound (tel K) rfl rfl rfl

example {D : BisimplicialSet.{0}} (g : D ⟶ HorizontalEnds.H) :
    let J := Terms.model (L := L) K hμ labelsAt (fun _ _ => D)
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (v : Entry μ G.1),
      (I).interpCtx Γ = some G ∧ J.interpCtx Γ = some F ∧
      (I).TermDenotes Γ G v.1 shortId v.2 ∧
      J.TermDenotes Γ F (pull σ v).1 shortId (pull σ v).2 ∧
      J.TermDenotes Γ F (pull σ v).1 longId (pull σ v).2 := by
  obtain ⟨G, F, σ, _, _, e, e', _, _, _, v, _, a, _, _, x, y⟩ :=
    (expanded K).tests (ctx := Γ) (hμ := hμ) (base := base) (base' := fun _ _ => D)
      (tel K) rfl g
  exact ⟨G, F, σ, v, e, e', a, x, y⟩

private def xy := Expr.pair x y

private theorem left_step : Eqn Γ.types (.fst xy) x A :=
  .sigmaFstBeta (code K 2 rfl) (code K 3 rfl) (typed_x K) (typed_y K)
    (by intro l e; cases e) rfl rfl

private theorem right_step : Eqn Γ.types (.snd xy) y A :=
  .sigmaSndBeta (code K 2 rfl) (code K 3 rfl) (typed_x K) (typed_y K)
    rfl rfl (by intro l e; cases e) rfl rfl

example : Derivable L (.termEq Γ (.fst xy) x A) ∧ (I).Valid (.termEq Γ (.fst xy) x A) :=
  (left_step K).sound (tel K) rfl rfl rfl

example : Derivable L (.termEq Γ (.snd xy) y A) ∧ (I).Valid (.termEq Γ (.snd xy) y A) :=
  (right_step K).sound (tel K) rfl rfl rfl

example :
    let j := Judgment.termEq Γ (.pair (.fst xy) (.snd xy)) xy (.sigma A (.var 3))
    Derivable L j ∧ (I).Valid j := by
  have d : Typed Γ.types xy (.sigma A (.var 3)) :=
    .pair (code K 2 rfl) (code K 3 rfl) (typed_x K) (typed_y K) (by intro l e; cases e) rfl
  exact (Comparison.sigmaEta (code K 2 rfl) (code K 3 rfl) d rfl rfl rfl).sound
    (tel K) rfl rfl rfl

-- The first projection also computes when the second type really
-- depends on a universe code. Reading that projection as a family code
-- for the second β rule is outside the current grammar.
private def pointed := Expr.pair A x
private def codes : Hints := fun _ _ => some (U, .var 0)
private theorem member : Typing (L := L) K codes Γ.cubes Γ.types A U :=
  .var (A := U) (i := 2) rfl

private theorem admissible : Admissible Γ.types U A := by
  intro l e
  cases e
  exact ⟨2, rfl, rfl⟩

private theorem pointed_typed : Typing (L := L) K codes Γ.cubes Γ.types pointed
    (.sigma U (.var 0)) :=
  .pair (univ_form K _) (code K 0 rfl) (member K)
    (.var (A := .var 0) (i := 1) rfl) admissible rfl

example :
    let j := Judgment.termEq Γ (.fst pointed) A U
    Derivable L j ∧ (Terms.model (L := L) K hμ codes base).Valid j :=
  (Comparison.sigmaFstBeta (univ_form K _) (code K 0 rfl) (member K)
    (.var (A := .var 0) (i := 1) rfl) admissible rfl rfl).sound (tel K) rfl rfl rfl

example :
    let j := Judgment.termEq Γ (.pair (.fst pointed) (.snd pointed)) pointed (.sigma U (.var 0))
    Derivable L j ∧ (Terms.model (L := L) K hμ codes base).Valid j :=
  (Comparison.sigmaEta (univ_form K _) (code K 0 rfl)
    (pointed_typed K) rfl rfl rfl).sound (tel K) rfl rfl rfl

example : Derivable L (.convTerm Γ (.snd pointed) x (.fst pointed)) ∧
    ¬ Admissible Γ.types U (.fst pointed) := by
  have u := (univ_form K Γ.types).erase ctx rfl
  have c : CheckedContext L (Γ.withTerm U) := .extendContext ctx u rfl
  have w := (code K (Δ := (Modality.id, U) :: Γ.types) 0 rfl).erase c rfl
  refine ⟨.sigmaPairSndBeta u w ((member K).erase ctx rfl rfl)
    IntervalObstruction.first rfl rfl rfl, ?_⟩
  intro h
  obtain ⟨_, bad, _⟩ := h (l := .zero) rfl
  cases bad

open RzkBridge.IntervalTelescope

private def concrete : Tel μ := ⟨context K, IntervalObstruction.telescope K⟩

-- Recover the concrete telescope in the ordinary evaluator, using
-- the same generic code and weakened slot as in DirectUniverses.
private theorem actual : (I).interpCtx Γ = some (concrete K) := by
  let G : Tel μ := ⟨HorizontalEnds.H, .base (M := ordinalSplit μ) HorizontalEnds.H⟩
  let V := push G (universeTy K)
  let a : Slot L K V 0 .zero :=
    ⟨zero, genericCode K, congrArg some (Substitution.pack ((K.family 0).stable (dropCode K))
      (a := (ordinalComprehension μ).generic (universeTy K)) rfl)⟩
  have u : evaluate (L := L) K hμ [] G U = some (universeTy K) :=
    eval_univ (L := L) (H := K) (G := G) (Γ := []) zero
  have e : evaluate (L := L) K hμ [(.id, U)] V (.var 0) = some (firstTy K) :=
    a.eval (Γ := [(.id, U)]) rfl
  have w : evaluate (L := L) K hμ [(.id, .var 0), (.id, U)] (push V (firstTy K))
      (.var 1) = some (secondTy K) :=
    a.eval_weaken (A := .var 0) (Γ := [(.id, U)]) (firstTy K) rfl
  change Formation.telescope (L := L) K hμ HorizontalEnds.H
    [(.id, .var 1), (.id, .var 0), (.id, U)] = _
  have empty : Formation.telescope (L := L) K hμ HorizontalEnds.H [] = some G := rfl
  have extra {γ : TyCtx} {D : Expr} {F : Tel μ} {T : RealizedTable μ μ F.1}
      (c : Formation.telescope (L := L) K hμ HorizontalEnds.H γ = some F)
      (d : evaluate (L := L) K hμ γ F D = some T) :
      Formation.telescope (L := L) K hμ HorizontalEnds.H ((.id, D) :: γ) =
        some (push F T) := by
    simp only [Formation.telescope, c, Option.bind_some, d, Option.map_some]
  exact extra (extra (extra empty u) e) w

private theorem distinct : older K ≠ newest K := by
  intro h
  have e := older_assign K false true
  rw [h, newest_assign] at e
  have w := congrArg (fun t : Section (ordinalSplit μ) (DecodedInterval.ambient K) =>
    t.val ≫ SelectedBool.read K 0 HorizontalEnds.H) e
  change (SelectedBool.value K 0 HorizontalEnds.H true).val ≫ _ =
    (SelectedBool.value K 0 HorizontalEnds.H false).val ≫ _ at w
  rw [SelectedBool.value_read, SelectedBool.value_read] at w
  have d := congrArg (fun f : HorizontalEnds.H ⟶ HorizontalEnds.Bit =>
    ((HorizontalEnds.left ≫ HorizontalEnds.ends ≫ f).app zeroDegree).app zeroDegree PUnit.unit) w
  exact Bool.false_ne_true d.symm

-- Replacing the second result by the first would identify opposite colors.
example : ¬ (I).Valid (.termEq Γ (.snd xy) x A) := by
  intro bad
  have d : Eqn Γ.types y (.snd xy) A := .symm (right_step K)
  have good := (d.sound (ctx := Γ) (base := base) (hμ := hμ) (tel K) rfl rfl rfl).2
  obtain ⟨F, ok, _, _, _, hy, hx⟩ := valid_trans (I) good bad
  have eq := Option.some.inj (ok.1.symm.trans (actual K hμ))
  subst F
  have r : K.cumulativeValues.read (IntervalObstruction.telescope K) 1 =
      K.cumulativeValues.read (IntervalObstruction.telescope K) 0 := hx.trans hy.symm
  rw [SectionValues.read, SectionValues.read, lookup_x, lookup_y,
    Option.map_some, Option.map_some] at r
  have h : older K = newest K := K.cumulativeValues.faithful (Option.some.inj r)
  exact distinct K h

open RzkBridge.Direct.Horizontal

private def endpoints : Horizontal.Cover HorizontalEnds.Bit where
  U := HorizontalEnds.Pt
  V := HorizontalEnds.Pt
  W := HorizontalEnds.EmptyContext
  i := HorizontalEnds.left
  j := HorizontalEnds.right
  l := HorizontalEnds.overlap
  r := HorizontalEnds.overlap
  left := inferInstance
  right := inferInstance
  meet := HorizontalEnds.meet
  covers := HorizontalEnds.cover

private abbrev bothEnds := Γ.withFace face

private def bitRow (m n : Degree) (b : Bool) :
    ShapeContexts.Points (horizontalInterval.diagram.obj m.unop.len n.unop.len) Γ.cubes :=
  ⟨fun i => match i with
    | 0 => .point (if b then horizontalInterval.one _ _ else horizontalInterval.zero _ _)
    | _+1 => .star, by
      intro i
      cases i
      · exact .point _
      · exact .star⟩

private def endPoints : Horizontal.Points bothEnds HorizontalEnds.Bit where
  row {m n} x := bitRow m n x
  ok := by
    intro m n x ψ h
    change ψ ∈ [face] at h
    simp at h
    subst ψ
    change Bool at x
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem namesLeft : Names endPoints left endpoints.i := by
  intro m n x
  change Bool at x
  cases x
  · exact ⟨fun _ => rfl, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  · constructor
    · rintro ⟨z⟩
      exact (Bool.false_ne_true z.property).elim
    · intro eq
      exact (horizontalInterval.zero_ne_one m.unop.len n.unop.len
        (ShapeContexts.Value.point.inj eq).symm).elim

private theorem namesRight : Names endPoints right endpoints.j := by
  intro m n x
  change Bool at x
  cases x
  · constructor
    · rintro ⟨z⟩
      exact (Bool.false_ne_true z.property.symm).elim
    · intro eq
      exact (horizontalInterval.zero_ne_one m.unop.len n.unop.len
        (ShapeContexts.Value.point.inj eq)).elim
  · exact ⟨fun _ => rfl, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩

example : ¬ Names endPoints left endpoints.j := by
  intro h
  obtain ⟨z⟩ := (h (m := zeroDegree) (n := zeroDegree) false).mpr rfl
  exact Bool.false_ne_true z.property.symm

-- Pull back both endpoint inclusions along the actual three-variable
-- projection to the two-point base.
example : ∃ (G : Tel μ) (q : G.1 ⟶ HorizontalEnds.Bit),
    Projects HorizontalEnds.Bit G q ∧
    let atlas := atCover bothEnds left right G (endPoints.pull q) (endpoints.pullbackCover q)
    let j := Judgment.hasType bothEnds b A
    Derivable L j ∧
      (Horizontal.model (L := L) K hμ labelsAt atlas (fun _ _ => HorizontalEnds.Bit)).Valid j := by
  obtain ⟨G, _, _, q, _, e, _, proj, _⟩ :=
    (tel K).change (hμ := hμ) (𝟙 HorizontalEnds.Bit)
  have rule : Horizontal.Rule (L := L) K labelsAt bothEnds left right x y A .zero :=
    ⟨tel K, rfl, code K 2 rfl, typed_x K, typed_y K, rfl, rfl, .assume (.head _)⟩
  have empty : TopeEntails Γ.cubes (((bothEnds.withFace left).withFace right).topes) .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  have overlap : Horizontal.Overlap (L := L) K labelsAt bothEnds left right x y A
      (endpoints.pullbackCover q) := .empty empty
    (Horizontal.Cover.empty (endpoints.comparison q) (by intro i j; exact inferInstanceAs (IsEmpty Empty)))
  exact ⟨G, q, proj, rule.sound (placed_at (ctx := bothEnds) (cover := endpoints.pullbackCover q) e
    (namesLeft.pull (endpoints.comparison q).leftExact)
    (namesRight.pull (endpoints.comparison q).rightExact) overlap)⟩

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

private def topPoints (C : BisimplicialSet.{0}) : Horizontal.Points Γ C where
  row {m n} _ := bitRow m n false
  ok := by intro _ _ _ _ h; cases h

private def topAtlas : Atlas μ where
  points δ G := if e : Γ = δ then some (e ▸ topPoints G.1) else none
  covers _ G φ ψ := if φ = .top ∧ ψ = .top then some (total G.1) else none

private theorem topHit {G : Tel μ} :
    select topAtlas Γ G .top .top = some (total G.1) := by
  apply select_of (by simp [topAtlas])
  have n : Names (topPoints G.1) .top (𝟙 G.1) := by
    intro _ _ x
    exact ⟨fun _ => trivial, fun _ => ⟨⟨x, rfl⟩⟩⟩
  exact ⟨topPoints G.1, by simp [topAtlas], n, n⟩

private def redex := Expr.app (.lam A (.var 0)) x

private theorem topRule : Horizontal.Rule (L := L) K labelsAt Γ .top .top redex x A .zero :=
  ⟨tel K, rfl, code K 2 rfl,
    .app (code K 2 rfl) (code K 3 rfl)
      (.lam (code K 2 rfl) (code K 3 rfl) (.var (A := A) (i := 0) rfl))
      (typed_x K) (by intro l e; cases e) rfl,
    typed_x K, rfl, rfl, .disjIntroL .topIntro⟩

private theorem onTop :
    Placed (L := L) K hμ labelsAt topAtlas HorizontalEnds.H Γ .top .top redex x A := by
  intro G _
  refine ⟨total G.1, topHit, .equal ?_⟩
  exact .piBeta (code K 2 rfl) (code K 3 rfl) (.var (A := A) (i := 0) rfl)
    (typed_x K) rfl (by intro l e; cases e) rfl (by intro _ _ _; trivial) (by trivial)

example :
    let j := Judgment.hasType Γ (.recOr .top redex .top x) A
    Derivable L j ∧ (Horizontal.model (L := L) K hμ labelsAt topAtlas base).Valid j :=
  (topRule K).sound (onTop K hμ)


private theorem totalChange : Respects (μ := μ) topAtlas topAtlas Γ .top .top := by
  intro G F τ c _ e
  have eq := Option.some.inj (topHit.symm.trans e)
  subst c
  have sq : IsPullback τ (𝟙 _) (𝟙 _) τ :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
  exact ⟨total F.1, topHit, ⟨⟨τ, τ, sq, sq⟩⟩⟩

example {D : BisimplicialSet.{0}} (g : D ⟶ HorizontalEnds.H) :
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1) (X : RealizedTable μ μ G.1)
        (s : Section (ordinalSplit μ) X),
      evaluateOr (L := L) K hμ labelsAt topAtlas Γ G X .top redex .top x = some s ∧
      evaluateOr (L := L) K hμ labelsAt topAtlas Γ F (X.reindex τ) .top redex .top x =
        some ((ordinalComprehension μ).reindex τ s) := by
  obtain ⟨G, F, τ, _, _, _, _, _, _, _, X, s, _, a, _, b⟩ :=
    (topRule K).tests (base := base) (onTop K hμ) totalChange g
  exact ⟨G, F, τ, X, s, a, b⟩

-- With the same total intersection, x and y cannot be pasted.
example : ¬ (Horizontal.model (L := L) K hμ labelsAt topAtlas base).Valid
    (.hasType Γ (.recOr .top x .top y) A) := by
  rintro ⟨G, ok, X, t, s, den⟩
  have eq := Option.some.inj (ok.1.symm.trans (actual K hμ))
  subst G
  have e : evaluate (L := L) K hμ Γ.types (concrete K) A = some (lookupTy K) := by
    let v : Slot L K (concrete K) 2 .zero := ⟨zero, lookupCode K, lookup_A K⟩
    exact (v.eval (Γ := Γ.types) rfl).trans (congrArg some (decode_lookup K))
  have tx := Option.some.inj (t.symm.trans e)
  subst X
  have bad : ¬ Agree (total (context K)) (older K) (newest K) := by
    intro h
    change 𝟙 _ ≫ 𝟙 _ ≫ (older K).val = 𝟙 _ ≫ 𝟙 _ ≫ (newest K).val at h
    exact distinct K (Subtype.ext (by simpa using h))
  have q := evaluate_or (L := L) (H := K) (hμ := hμ) (hints := labelsAt)
    (atlas := topAtlas) (ctx := Γ) (G := concrete K) (φ := .top) (ψ := .top)
    (x := x) (y := y) (v := older K) (z := newest K) (cover := total (context K))
    topHit (lookup_x K) (lookup_y K)
  have impossible : none = some s := (q.trans (combine_none _ _ bad)).symm.trans den
  cases impossible

example :
    let j := Judgment.convTerm Γ (.recOr .top redex .top x) redex A
    Derivable L j ∧ (Horizontal.model (L := L) K hμ labelsAt topAtlas base).Valid j :=
  (topRule K).betaLeft (onTop K hμ) .topIntro

example :
    let j := Judgment.convTerm Γ (.recOr .top redex .top x) x A
    Derivable L j ∧ (Horizontal.model (L := L) K hμ labelsAt topAtlas base).Valid j :=
  (topRule K).betaRight (onTop K hμ) .topIntro

-- The reversed top/bottom cover from the first review cannot return y.
-- An empty left piece in bidegree (0,0) already rules it out.
example (atlas : Atlas μ) (c : Horizontal.Cover (concrete K).1)
    (raw : atlas.covers Γ (concrete K) .top .bot = some c)
    (empty : IsEmpty ((c.U.obj zeroDegree).obj zeroDegree)) :
    ¬ (Horizontal.model (L := L) K hμ labelsAt atlas base).Valid
      (.hasType Γ (.recOr .top x .bot y) A) := by
  rintro ⟨G, ok, X, _, s, den⟩
  have eq := Option.some.inj (ok.1.symm.trans (actual K hμ))
  subst G
  have miss : select atlas Γ (concrete K) .top .bot = none := by
    cases hit : select atlas Γ (concrete K) .top .bot with
    | none => rfl
    | some d =>
      obtain ⟨_, _, name, _⟩ := selected hit
      unfold select at hit
      rw [raw, Option.bind_some] at hit
      split at hit <;> cases hit
      let a := HorizontalEnds.left ≫ HorizontalEnds.ends ≫ assign K false true
      obtain ⟨z⟩ := name.full .topIntro (((a.app zeroDegree).app zeroDegree) PUnit.unit)
      exact (empty.false z.val).elim
  change evaluateOr (L := L) K hμ labelsAt atlas Γ (concrete K) X .top x .bot y = some s at den
  simp [evaluateOr, miss] at den



-- Evaluate both endpoints of η on the same changed telescope.
example {D : BisimplicialSet.{0}} (g : D ⟶ HorizontalEnds.H) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (v : Entry μ G.1),
      telescope (L := L) K hμ HorizontalEnds.H Γ.types = some G ∧
      telescope (L := L) K hμ D Γ.types = some F ∧
      Computes (L := L) K hμ labelsAt Γ.types G shortId (.pi A (.var 3)) v ∧
      Computes (L := L) K hμ labelsAt Γ.types G longId (.pi A (.var 3)) v ∧
      Computes (L := L) K hμ labelsAt Γ.types F shortId (.pi A (.var 3)) (pull σ v) ∧
      Computes (L := L) K hμ labelsAt Γ.types F longId (.pi A (.var 3)) (pull σ v) := by
  have d := Tests.comparisons (ctx := Γ) (W := world K hμ) (tel K) rfl (expanded K)
  obtain ⟨G, F, σ, _, _, e, e', _, _, _, v, h⟩ := d.tests (Tests.contexts (tel K)) g
  exact ⟨G, F, σ, v, e, e', h⟩

-- Substitute x for the newest variable in both endpoints of β.
-- This removes one binder and lowers both labels of the application.
private abbrev appX := Expr.app shortId x

example :
    ∃ (F : Tel μ) (z : Entry μ F.1),
      telescope (L := L) K hμ HorizontalEnds.H Γ.types = some F ∧
      Computes (L := L) K hμ labelsAt Γ.types F appX A z ∧
      Computes (L := L) K hμ labelsAt Γ.types F x A z := by
  have t := Telescope.extend (tel K) (code K 2 rfl)
  have law := Tests.comparisons (ctx := Γ.withTerm A) (W := world K hμ) t rfl (one_step K)
  obtain ⟨F, f, _, s, vars⟩ := (tel K).compute (hμ := hμ) HorizontalEnds.H
  obtain ⟨z, c⟩ := (typed_x K).compute s vars
  have m := instantiate s c.type z.2 (a := x) (by intro l e; cases e)
    (by intro i eq; cases eq; exact c.term)
  have images := Images.single (keys := labelsAt) (typed_x K) vars s
    (by intro _ _ _; trivial) c.term
  have e : telescope (L := L) K hμ HorizontalEnds.H Δ = some (push F z.1) := by
    change (Formation.telescope (L := L) K hμ HorizontalEnds.H Γ.types).bind
      (fun B => (evaluate (L := L) K hμ Γ.types B A).map (push B)) = _
    rw [f, Option.bind_some, c.type, Option.map_some]
  let left := Tests.Route.term (body_typed K)
  let right : Tests.Route (L := L) K labelsAt Γ.cubes Δ (.var 0) :=
    .beta (code K 3 rfl) (.var (A := .var 3) (i := 0) rfl)
      (.var (A := A) (i := 0) rfl) (by intro l e; cases e)
      (by intro _ _ _; trivial) (by trivial)
  have fit : Tests.Fits labelsAt Γ.types (.single x) left := by
    refine ⟨?_, ?_, by trivial⟩
    · intro X Y eq
      change some (Expr.var 3, Expr.var 4) = some (X, Y) at eq
      cases eq
      rfl
    · simp [Aligned]
  have fit' : Tests.Fits labelsAt Γ.types (.single x) right :=
    ⟨by intro _ _ _; trivial, by trivial⟩
  obtain ⟨v, _, _, a, b⟩ := law.2.2 left right e m images fit fit'
  exact ⟨F, pull z.2.val v, f, a, b⟩


-- Keeping the old labels after removing a binder breaks alignment.
example : ¬ Aligned labelsAt (fun _ _ => some (.var 3, .var 4))
    Γ.cubes Δ Γ.types (.single x) body := by
  intro aligned
  have bad := aligned.1 (A := .var 3) (B := .var 4) rfl
  cases bad

-- With those stale labels the very same substituted redex no longer runs.
example (F : Tel μ) :
    run (L := L) K hμ (fun _ _ => some (.var 3, .var 4)) Γ.types F appX = none := by
  have miss : evaluate (L := L) K hμ Γ.types F (.var 3) = none := rfl
  have err : binder (L := L) K hμ (fun _ _ => some (.var 3, .var 4)) Γ.types F appX = none := by
    simp only [binder, Option.bind_some, miss, Option.bind_none]
  unfold appX at *
  simp only [run, err, Option.bind_eq_bind, Option.bind_none]

end
