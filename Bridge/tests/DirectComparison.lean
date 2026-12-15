import RzkBridge.DirectLocalBranches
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

namespace LocalControls
noncomputable section
open RzkBridge.Direct.Horizontal
open LocalBranches (Geometry find found)
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (F : PrefixFace.Change K)
local notation "G₀" => PrefixFace.tel K F
local notation "X₀" => PrefixFace.ambient K F
local notation "p₀" => endPoints.pull F.toBase
private def inner := Expr.recOr left x left x
private def outer := Expr.recOr left inner right y

private theorem inner_typed : Derivable L (.hasType (bothEnds.withFace left) inner A) := by
  have a := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have v := a.assumeFace (φ := left) rfl
  exact .recOr ((form.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl)
    v v (.termRefl (v.assumeFace (φ := left) rfl)) (.disjIntroL (.assume (.head _)))

attribute [local instance] Horizontal.Cover.left Horizontal.Cover.right

private theorem nested {B : Tel μ} (q : B.1 ⟶ HorizontalEnds.Bit)
    {Z : RealizedTable μ μ B.1} {u v : Section (ordinalSplit μ) Z}
    (i : Substitution.slot B 1 = some ⟨Z, u⟩) (j : Substitution.slot B 0 = some ⟨Z, v⟩) : LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds outer := by
  have g : Geometry (endPoints.pull q) (𝟙 B.1) left right (endpoints.pullbackCover q) :=
    ⟨namesLeft.pull (endpoints.comparison q).leftExact,
      namesRight.pull (endpoints.comparison q).rightExact⟩
  obtain ⟨c, e⟩ := LocalBranches.choose g
  have h := LocalBranches.found e
  have n : Names ((endPoints.pull q).pull (c.i ≫ 𝟙 B.1)) left (𝟙 c.U) := by
    intro m n z
    exact ⟨fun _ => (h.1 _).mp ⟨⟨z, rfl⟩⟩, fun _ => ⟨⟨z, rfl⟩⟩⟩
  obtain ⟨d, b⟩ := LocalBranches.choose
    (show Geometry (endPoints.pull q) (c.i ≫ 𝟙 B.1) left left (total c.U) from ⟨n, n⟩)
  have a := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have vx := a.assumeFace (φ := left) rfl
  have w := second.assumeFace (φ := face) rfl
  have empty : TopeEntails Γ.cubes (((bothEnds.withFace left).withFace right).topes) .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  have ty := form.assumeFace (φ := face) rfl
  refine .ofConversion ty rfl (fun _ _ w => (endPoints.pull q).ok w) e ?_
    (.var (v := v) (i := 0) (w.assumeFace (φ := right) rfl) j)
    (.absurd (inner_typed.assumeFace (φ := right) rfl)
      ((w.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl) empty)
    (.assume (.head _))
  exact .join (ty.assumeFace (φ := left) rfl) b (.var (v := u) (i := 1) vx i) (.var (v := u) (i := 1) vx i)
    (.termRefl (vx.assumeFace (φ := left) rfl)) (.refl _) (.disjIntroL (.assume (.head _)))

variable (large : μ.IsInaccessible)
local notation "I₀" => interpret L K (PrefixFace.program K F large)
local notation "atlas₀" => atCover bothEnds left right (G₀) (p₀) (endpoints.pullbackCover F.toBase)

private theorem moved {D : BisimplicialSet.{0}} {B : Tel μ} (q : B.1 ⟶ HorizontalEnds.Bit)
    (s : B.1 ⟶ D) (Z : RealizedTable μ μ D) (u v : Section (ordinalSplit μ) Z)
    (i : Substitution.slot B 1 = some ((SectionValues.tagged (ordinalComprehension μ)).pull s ⟨Z,u⟩))
    (j : Substitution.slot B 0 = some ((SectionValues.tagged (ordinalComprehension μ)).pull s ⟨Z,v⟩)) :
    LocalBranches.Rule B (Z.reindex s) (endPoints.pull q) L A (𝟙 B.1) bothEnds outer :=
  nested (B := B) (Z := Z.reindex s) (u := (ordinalComprehension μ).reindex s u)
    (v := (ordinalComprehension μ).reindex s v) q i j

private theorem concrete :
    LocalBranches.Rule (G₀) (X₀) (p₀) L A (𝟙 (G₀).1) bothEnds outer := by
  refine moved (B := G₀) F.toBase F.map (IntervalTelescope.lookupTy K)
    (IntervalTelescope.older K) (IntervalTelescope.newest K) ?_ ?_
  · have i := F.lookup 1
    rw [lookup_x] at i
    exact i
  · have j := F.lookup 0
    rw [lookup_y] at j
    exact j

private theorem atPoints {δ : Context} {B : Tel μ} (p : Points δ B.1)
    (φ ψ : Tope) (c : Horizontal.Cover B.1) :
    (atCover δ φ ψ B p c).points δ B = some p := by simp [atCover]

private theorem realized {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {δ : Context} (p : Points δ B.1) (c : Horizontal.Cover B.1)
    (φ ψ : Tope) (a b T : Expr) (J : PartialInterpretation (ordinary μ) L)
    (h : J.ContextReady δ B) (ty : J.interpType δ B T = some Z)
    (miss : J.interpOtherTerm δ B Z (.recOr φ a ψ b) = none)
    (r : LocalBranches.Rule B Z p L T (𝟙 B.1) δ (.recOr φ a ψ b)) :
    Derivable L (.hasType δ (.recOr φ a ψ b) T) ∧
    (LocalBranches.model J (atCover δ φ ψ B p c)).Valid
      (.hasType δ (.recOr φ a ψ b) T) := by
  obtain ⟨raw, v, _⟩ := LocalBranches.sound (G := B) (I := J) (γ := δ) (T := Z)
    (A := T) (φ := φ) (ψ := ψ) (x := a) (y := b) (p := p)
    (atlas := atCover δ φ ψ B p c) h.1 h.2.1 h.2.2 ty (atPoints (B := B) p φ ψ c) miss r
  exact ⟨raw, v⟩

private theorem atChart {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {δ : Context} (p : Points δ B.1) (c : Horizontal.Cover B.1)
    (φ ψ : Tope) (a b T : Expr) (H : OrdinalHierarchy μ L.height)
    {Q : Program μ} {ops : LocalOps B}
    (s : Selected L Q δ ops) (ty : ops.ty T = some Z)
    (miss : ops.term Z (.recOr φ a ψ b) = none)
    (r : LocalBranches.Rule B Z p L T (𝟙 B.1) δ (.recOr φ a ψ b)) :
    Derivable L (.hasType δ (.recOr φ a ψ b) T) ∧
    (LocalBranches.model (interpret L H Q) (atCover δ φ ψ B p c)).Valid
      (.hasType δ (.recOr φ a ψ b) T) :=
  realized (B := B) (Z := Z) p c φ ψ a b T (interpret L H Q)
    (s.ready (H := H)) ((s.type (H := H) T).trans ty) ((s.term (H := H) Z _).trans miss) r

example :
    Derivable L (.hasType bothEnds outer A) ∧
    (LocalBranches.model (I₀) (atlas₀)).Valid (.hasType bothEnds outer A) :=
  atChart (B := G₀) (Z := X₀) (p₀) (endpoints.pullbackCover F.toBase)
    left right inner y A K (PrefixFace.select K F large) (PrefixFace.ambient_type K F) rfl (concrete K F)

-- No global left-left covering can contain this point of the right piece.
private theorem noGlobal {B : Tel μ} (Z : RealizedTable μ μ B.1)
    (q : B.1 ⟶ HorizontalEnds.Bit) (s : HorizontalEnds.Bit ⟶ B.1) (h : s ≫ q = 𝟙 _) :
    LocalBranches.read B Z (endPoints.pull q) (𝟙 B.1) inner = none := by
  have miss : find (endPoints.pull q) (𝟙 B.1) left left = none := by
    cases e : find (endPoints.pull q) (𝟙 B.1) left left with
    | none => rfl
    | some c =>
      have g := found e
      let z := ((s.app zeroDegree).app zeroDegree) true
      have r : ((q.app zeroDegree).app zeroDegree) z = true :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h zeroDegree) zeroDegree) true
      have l : ShapeContexts.holds horizontalInterval
          ((endPoints.pull q).row (m := zeroDegree) (n := zeroDegree) z).val left := by
        rcases c.covers z with a | b
        · exact (g.1 _).mp a
        · exact (g.2 _).mp b
      obtain ⟨t⟩ := (namesLeft (m := zeroDegree) (n := zeroDegree) _).mpr l
      exact (Bool.false_ne_true (t.property.trans r)).elim
  rw [inner, LocalBranches.read, miss]
  rfl

example : LocalBranches.read (G₀) (X₀) (p₀) (𝟙 (G₀).1) inner = none := by
  refine noGlobal (B := G₀) (X₀) F.toBase
    (IntervalBoundary.onFace K false true ≫ PrefixFace.lift K F) ?_
  rw [← PrefixFace.overFace_vertex, Category.assoc, ← Category.assoc (PrefixFace.lift _ _),
    PrefixFace.lift_overFace, Category.id_comp, IntervalBoundary.onFace_vertex]

-- Compare the two independent evaluators, including the original
-- chart whose earlier successful result takes precedence.
private theorem sameSection :
    LocalBranches.read (G₀) (X₀) (p₀) (𝟙 (G₀).1) b =
      some (PrefixFace.value K F (IntervalBoundary.recOr K)) := by
  have g : Geometry (p₀) (𝟙 (G₀).1) left right (endpoints.pullbackCover F.toBase) :=
    ⟨namesLeft.pull (endpoints.comparison F.toBase).leftExact,
      namesRight.pull (endpoints.comparison F.toBase).rightExact⟩
  obtain ⟨c, h⟩ := LocalBranches.choose g
  refine LocalBranches.onPrefix K F endPoints namesLeft namesRight h (i := 1) (j := 0)
    (IntervalTelescope.older K) (IntervalTelescope.newest K) ?_ ?_
  · have u := F.lookup 1
    rw [lookup_x] at u
    exact u
  · have u := F.lookup 0
    rw [lookup_y] at u
    exact u

private theorem installedAgreement :
    (I₀).interpOtherTerm bothEnds (G₀) (X₀) b =
      LocalBranches.read (G₀) (X₀) (p₀) (𝟙 (G₀).1) b := by
  rw [sameSection K F]
  apply ((PrefixFace.select K F large).term (H := K) (X₀) b).trans
  exact PrefixFace.read_b K F large

-- Read each branch on the supplied endpoint cover even if descent
-- picked a different representative for each guarded piece.
example :
    let d := endpoints.pullbackCover F.toBase
    ∃ v, LocalBranches.read (G₀) (X₀) (p₀) (𝟙 (G₀).1) outer = some v ∧
      LocalBranches.read (G₀) (X₀) (p₀) (d.i ≫ 𝟙 (G₀).1) inner =
        some (LocalBranches.restrict v d.i) ∧
      LocalBranches.read (G₀) (X₀) (p₀) (d.j ≫ 𝟙 (G₀).1) y =
        some (LocalBranches.restrict v d.j) := by
  have g : Geometry (p₀) (𝟙 (G₀).1) left right (endpoints.pullbackCover F.toBase) :=
    ⟨namesLeft.pull (endpoints.comparison F.toBase).leftExact,
      namesRight.pull (endpoints.comparison F.toBase).rightExact⟩
  obtain ⟨v, e⟩ := (concrete K F).sound.2
  exact ⟨v, e, LocalBranches.split_named e g⟩

-- Both branches live on the whole left piece. Their syntax differs.
-- Agreement computes the left inner join on the non-disjoint overlap.
private def twice := Expr.recOr left inner left x

private theorem onLeft {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {v : Section (ordinalSplit μ) Z} (slot : Substitution.slot B 1 = some ⟨Z, v⟩)
    {C : BisimplicialSet.{0}} {σ : C ⟶ B.1} {p : Points bothEnds B.1}
    (all : Names (p.pull σ) left (𝟙 C)) :
    Derivable L (.hasType (bothEnds.withFace left) twice A) ∧
    ∃ z, LocalBranches.read B Z p σ twice = some z ∧
         LocalBranches.read B Z p σ x = some z := by
  obtain ⟨c, hit⟩ := LocalBranches.choose
    (show Geometry p σ left left (total C) from ⟨all, all⟩)
  have top : ∀ {D : BisimplicialSet.{0}} (f : D ⟶ C),
      Names (p.pull (f ≫ σ)) left (𝟙 D) := by
    intro D f m n t
    exact ⟨fun _ => (all _).mp ⟨⟨((f.app m).app n) t, rfl⟩⟩, fun _ => ⟨⟨t, rfl⟩⟩⟩
  obtain ⟨d, e⟩ := LocalBranches.choose
    (show Geometry p (c.i ≫ σ) left left (total c.U) from ⟨top c.i, top c.i⟩)
  have ty := (form.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have a := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have b₁ := a.assumeFace (φ := left) rfl
  have b₂ := b₁.assumeFace (φ := left) rfl
  have b₃ := b₂.assumeFace (φ := left) rfl
  have i := (inner_typed.assumeFace (φ := left) rfl).assumeFace (φ := left) rfl
  have rule : LocalBranches.Rule B Z p L A σ (bothEnds.withFace left) twice := by
    have support : LocalBranches.Supports (p.pull σ) bothEnds.topes := fun _ _ w => (p.pull σ).ok w
    refine .ofConversion ty rfl (support.face all) hit ?_ (.var (v := v) (i := 1) b₁ slot)
      (.left i b₃ (.assume (.head _))) (.disjIntroL (.assume (.head _)))
    exact .join (ty.assumeFace (φ := left) rfl) e
      (.var (v := v) (i := 1) b₂ slot) (.var (v := v) (i := 1) b₂ slot)
      (.termRefl b₃) (.refl _) (.disjIntroL (.assume (.head _)))
  obtain ⟨raw, z, h⟩ := rule.sound
  exact ⟨raw, z, h, LocalBranches.betaRight h all⟩

example :
    let i := (endpoints.pullbackCover F.toBase).i
    ∃ z, LocalBranches.read (G₀) (X₀) (p₀) i twice = some z ∧
         LocalBranches.read (G₀) (X₀) (p₀) i x = some z := by
  have h := F.lookup 1
  rw [lookup_x] at h
  have g := namesLeft.pull (endpoints.comparison F.toBase).leftExact
  have all : Names ((p₀).pull (endpoints.pullbackCover F.toBase).i) left (𝟙 _) := by
    intro m n t
    exact ⟨fun _ => (g _).mp ⟨⟨t, rfl⟩⟩, fun _ => ⟨⟨t, rfl⟩⟩⟩
  exact (onLeft (B := G₀) (Z := X₀)
    (v := (ordinalComprehension μ).reindex F.map (IntervalTelescope.older K)) h all).2

-- The original chart has no fourth slot. Extend by one variable,
-- then replace both old variables by joins on the two full pieces.
private def images : TermSubst :=
  fun i => .recOr .top (.var (i + 1)) .top (.var (i + 1))

open Substitution
private theorem nonvar {δ : Context} {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {p : Points δ B.1} {v : Section (ordinalSplit μ) Z}
    (e : LocalBranches.read B Z p (𝟙 B.1) outer = some v) (a : Expr) :
    let D := push B Z
    let Y := Z.reindex Z.display.proj
    let q := LocalBranches.weakenPoints (G := B) p a Z
    LocalBranches.read D Y q (𝟙 D.1) (outer.renameTerm Nat.succ) =
      some ((ordinalComprehension μ).reindex Z.display.proj v) ∧
    LocalBranches.read D Y q (𝟙 D.1) (outer.substTerm δ.cubes images) =
      some ((ordinalComprehension μ).reindex Z.display.proj v) := by
  intro D Y q
  have t : LocalBranches.Tracks (G := B) (F := D) p q Z.display.proj := by
    intro m n z φ
    rfl
  have all : Names (q.pull (𝟙 D.1)) .top (𝟙 D.1) := by
    intro m n z
    exact ⟨fun _ => trivial, fun _ => ⟨⟨z, rfl⟩⟩⟩
  have c : Geometry q (𝟙 D.1) .top .top (total D.1) := ⟨all, all⟩
  have r : LocalBranches.Sends B D Z q images Z.display.proj :=
    (LocalBranches.sends_rename (T := Z) (Renames.drop B Z)).covered c
  exact ⟨LocalBranches.weaken (A := a) (X := Z) e, LocalBranches.subst_section t r δ.cubes e⟩

example :
    let D := push (G₀) (X₀)
    let Y := (X₀).reindex (X₀).display.proj
    let q := LocalBranches.weakenPoints (G := G₀) (p₀) A (X₀)
    ∃ v : Section (ordinalSplit μ) (X₀),
      LocalBranches.read (G₀) (X₀) (p₀) (𝟙 (G₀).1) outer = some v ∧
      LocalBranches.read D Y q (𝟙 D.1) (outer.renameTerm Nat.succ) =
        some ((ordinalComprehension μ).reindex (X₀).display.proj v) ∧
      LocalBranches.read D Y q (𝟙 D.1) (outer.substTerm bothEnds.cubes images) =
        some ((ordinalComprehension μ).reindex (X₀).display.proj v) := by
  obtain ⟨v, e⟩ := (concrete K F).sound.2
  exact ⟨v, e, nonvar e A⟩

-- Neither the map alone nor a well-sorted point assignment is enough.
private def fixedLeft (B : BisimplicialSet.{0}) : Points bothEnds B where
  row {m n} _ := bitRow m n false
  ok := by
    intro m n z θ h
    change θ ∈ [face] at h
    simp at h
    subst θ
    exact Or.inl rfl

private theorem missesRight {B : Tel μ} (q : B.1 ⟶ HorizontalEnds.Bit)
    (s : HorizontalEnds.Bit ⟶ B.1) (h : s ≫ q = 𝟙 _) :
    ¬ LocalBranches.Tracks (G := B) (F := B) (endPoints.pull q) (fixedLeft B.1) (𝟙 B.1) := by
  intro track
  let z := ((s.app zeroDegree).app zeroDegree) true
  have same : ((q.app zeroDegree).app zeroDegree) z = true :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h zeroDegree) zeroDegree) true
  have bad := (track (m := zeroDegree) (n := zeroDegree) z left).mpr rfl
  obtain ⟨u⟩ := (namesLeft (m := zeroDegree) (n := zeroDegree) _).mpr bad
  exact Bool.false_ne_true (u.property.trans same)

example :
    LocalBranches.Tracks (G := G₀) (F := G₀) (p₀) (p₀) (𝟙 (G₀).1) ∧
    ¬ LocalBranches.Tracks (G := G₀) (F := G₀) (p₀) (fixedLeft (G₀).1) (𝟙 (G₀).1) := by
  refine ⟨fun _ _ _ _ => Iff.rfl, missesRight (B := G₀) F.toBase
    (IntervalBoundary.onFace K false true ≫ PrefixFace.lift K F) ?_⟩
  rw [← PrefixFace.overFace_vertex, Category.assoc, ← Category.assoc (PrefixFace.lift _ _),
    PrefixFace.lift_overFace, Category.id_comp, IntervalBoundary.onFace_vertex]

private theorem absentImage {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (p : Points bothEnds B.1) {v : Section (ordinalSplit μ) Z}
    (i : slot B 1 = some ⟨Z, v⟩) (bad : slot B 3 = none) :
    ¬ LocalBranches.Sends B B Z p (fun _ => .var 3) (𝟙 B.1) := by
  intro r
  have e := r i
  rw [LocalBranches.read, bad] at e
  cases e

example :
    LocalBranches.Sends (G₀) (G₀) (X₀) (p₀) Expr.var (𝟙 (G₀).1) ∧
    ¬ LocalBranches.Sends (G₀) (G₀) (X₀) (p₀) (fun _ => .var 3) (𝟙 (G₀).1) := by
  have h := F.lookup 1
  rw [lookup_x] at h
  exact ⟨LocalBranches.sends_rename (Renames.refl _),
    absentImage (B := G₀) (Z := X₀) (p₀)
      (v := (ordinalComprehension μ).reindex F.map (IntervalTelescope.older K)) h
      ((F.lookup 3).trans rfl)⟩

private def duplicate := Expr.recOr .top x .top x

-- Replace only the older element by a covered term. The universe code
-- and the other element retain their original positions.
private def expand : TermSubst := fun i => if i = 1 then duplicate else .var i
private def nestedCopy := Expr.recOr .top duplicate .top duplicate

private theorem typedExpand : CheckedTermSubst L bothEnds bothEnds.types expand where
  target := (first.assumeFace (φ := face) rfl).checkedContext
  scopeProof := by
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | n + 3 => omega
  imageTyping := by
    intro i T h
    have v := first.assumeFace (φ := face) rfl
    have w := v.assumeFace (φ := .top) rfl
    match i with
    | 0 =>
      cases h
      exact second.assumeFace (φ := face) rfl
    | 1 =>
      cases h
      exact .recOr (form.assumeFace (φ := face) rfl) w w
        (.termRefl (w.assumeFace (φ := .top) rfl)) (.disjIntroL .topIntro)
    | 2 =>
      cases h
      exact .var (A := U) (i := 2) v.checkedContext rfl
    | n + 3 => cases h

private theorem expandReads {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (p : Points bothEnds B.1) (top : Names (p.pull (𝟙 B.1)) .top (𝟙 B.1)) :
    LocalBranches.Sends B B Z p expand (𝟙 B.1) := by
  have base := LocalBranches.sends_rename (q := p) (T := Z) (Renames.refl B)
  have c : Geometry p (𝟙 B.1) .top .top (total B.1) := ⟨top, top⟩
  intro i v e
  by_cases h : i = 1
  · subst i
    exact LocalBranches.repeat_read c (base e)
  · rw [expand, ite_eq_right h]
    exact base e

private def Compared (J : PartialInterpretation (ordinary μ) L) (a : Atlas μ) : Prop :=
  (Derivable L (.convTerm bothEnds duplicate x A) ∧
    (LocalBranches.model J a).Valid (.convTerm bothEnds duplicate x A)) ∧
  (Derivable L (.convTerm bothEnds nestedCopy duplicate A) ∧
    (LocalBranches.model J a).Valid (.convTerm bothEnds nestedCopy duplicate A))

private theorem dupData {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {v : Section (ordinalSplit μ) Z} (p : Points bothEnds B.1)
    (slot : Substitution.slot B 1 = some ⟨Z, v⟩) :
    Names (p.pull (𝟙 B.1)) .top (𝟙 B.1) ∧
    LocalBranches.LocalConversion L bothEnds A duplicate x ∧
    LocalBranches.Rule B Z p L A (𝟙 B.1) bothEnds duplicate ∧
    LocalBranches.Rule B Z p L A (𝟙 B.1) bothEnds x := by
  have top : Names (p.pull (𝟙 B.1)) .top (𝟙 B.1) := by
    intro m n t
    exact ⟨fun _ => trivial, fun _ => ⟨⟨t, rfl⟩⟩⟩
  obtain ⟨c, hit⟩ := LocalBranches.choose
    (show Geometry p (𝟙 B.1) .top .top (total B.1) from ⟨top, top⟩)
  have h := first.assumeFace (φ := face) rfl
  have t := h.assumeFace (φ := .top) rfl
  have d : LocalBranches.Rule B Z p L A (𝟙 B.1) bothEnds duplicate :=
    .ofConversion (form.assumeFace (φ := face) rfl) rfl (fun _ _ w => p.ok w) hit
      (.var (v := v) (i := 1) t slot) (.var (v := v) (i := 1) t slot)
      (.refl (t.assumeFace (φ := .top) rfl)) (.disjIntroL .topIntro)
  exact ⟨top, .left d.sound.1 t .topIntro, d, .var (v := v) (i := 1) h slot⟩

private theorem computes {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {p : Points bothEnds B.1} {v : Section (ordinalSplit μ) Z}
    {J : PartialInterpretation (ordinary μ) L} {a : Atlas μ}
    (cmp : J.comprehension = ordinalComprehension μ)
    (ready : J.ContextReady bothEnds B)
    (ty : J.interpType bothEnds B A = some Z)
    (points : a.points bothEnds B = some p)
    (slot : Substitution.slot B 1 = some ⟨Z, v⟩)
    (miss : J.interpOtherTerm bothEnds B Z duplicate = none)
    (miss₂ : J.interpOtherTerm bothEnds B Z nestedCopy = none) : Compared J a := by
  obtain ⟨top, step, d, vx⟩ := dupData (B := B) (Z := Z) (v := v) p slot
  have r := LocalBranches.conversion cmp ready ty points d vx
    step (.inl miss) trivial

  have g : LocalBranches.Tracks (G := B) (F := B) p p (𝟙 B.1) := by
    intro m n w φ
    rfl
  have table : J.interpType bothEnds B A = some (Z.reindex (𝟙 B.1)) := by
    rw [RealizedTable.reindex_id, ty]
  have m : LocalBranches.Compatible J B p (Z.reindex (𝟙 B.1)) nestedCopy := by
    rw [RealizedTable.reindex_id]
    exact .inl miss₂
  have n : LocalBranches.Compatible J B p (Z.reindex (𝟙 B.1)) duplicate := by
    rw [RealizedTable.reindex_id]
    exact .inl miss
  have s := LocalBranches.conversion_subst typedExpand g (expandReads (B := B) (Z := Z) p top)
    d vx step
    cmp ready table points m n
  exact ⟨⟨r.1, r.2.1⟩, s.1, s.2.1⟩

private theorem computesAt {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (p : Points bothEnds B.1) (c : Horizontal.Cover B.1)
    (H : OrdinalHierarchy μ L.height) {Q : Program μ} {ops : LocalOps B}
    (s : Selected L Q bothEnds ops) (ty : ops.ty A = some Z)
    (miss : ops.term Z duplicate = none) (miss₂ : ops.term Z nestedCopy = none)
    (v : Section (ordinalSplit μ) Z) (slot : Substitution.slot B 1 = some ⟨Z, v⟩) :
    Compared (interpret L H Q) (atCover bothEnds left right B p c) :=
  computes (B := B) (Z := Z) (p := p) (J := interpret L H Q)
    (a := atCover bothEnds left right B p c) (v := v)
    rfl (s.ready (H := H)) ((s.type (H := H) A).trans ty)
    (atPoints (B := B) p left right c) slot ((s.term (H := H) Z duplicate).trans miss)
    ((s.term (H := H) Z nestedCopy).trans miss₂)

example : Compared (I₀) (atlas₀) := by
  have i := F.lookup 1
  rw [lookup_x] at i
  exact computesAt (B := G₀) (Z := X₀) (p₀) (endpoints.pullbackCover F.toBase)
    K (PrefixFace.select K F large) (PrefixFace.ambient_type K F) rfl rfl
    ((ordinalComprehension μ).reindex F.map (IntervalTelescope.older K)) i

-- An installed value cannot be silently displaced by another result.
example {B : Tel μ} {Z : RealizedTable μ μ B.1} {p : Points bothEnds B.1}
    {J : PartialInterpretation (ordinary μ) L} {v w : Section (ordinalSplit μ) Z}
    (prior : J.interpOtherTerm bothEnds B Z duplicate = some v)
    (now : LocalBranches.read B Z p (𝟙 B.1) duplicate = some w) (different : v ≠ w) :
    ¬ LocalBranches.Compatible J B p Z duplicate := by
  intro fit
  rcases fit with miss | eq
  · cases prior.symm.trans miss
  · exact different (Option.some.inj (prior.symm.trans (eq.trans now)))

-- The already occupied original disjunction computes the expected section.
example : LocalBranches.Compatible (I₀) (G₀) (p₀) (X₀) b := by
  exact .inr (installedAgreement K F large)

-- The fresh cube coordinate is fixed at zero. Endpoint guards must read
-- the old coordinate at index one, which still sees both colors.
private abbrev shift := CubeSubst.weaken .interval bothEnds.cubes
private abbrev shifted := bothEnds.substCube shift

private def shiftRow (m n : Degree) (b : Bool) :
    ShapeContexts.Points (horizontalInterval.diagram.obj m.unop.len n.unop.len) shifted.cubes :=
  ⟨fun i => match i with
    | 0 => .point (horizontalInterval.zero _ _)
    | k+1 => (bitRow m n b).val k, by
      intro i
      cases i with
      | zero => exact .point _
      | succ k => exact (bitRow m n b).property k⟩

private def shiftEnds : Points shifted HorizontalEnds.Bit where
  row {m n} z := shiftRow m n z
  ok := by
    intro m n z θ h
    change θ ∈ [face.subst shift] at h
    simp only [List.mem_singleton] at h
    subst θ
    change Bool at z
    cases z
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem shiftRows {B : Tel μ} (f : B.1 ⟶ HorizontalEnds.Bit) :
    LocalBranches.CubeRows shift ((endPoints.pull f).pull (𝟙 B.1)) (shiftEnds.pull f) := by
  intro m n w
  apply Subtype.ext
  funext i
  cases i <;> rfl

-- The image itself mentions the old coordinate, on both branches.
private def faceCopy := Expr.recOr left x right x
private def faceExpand : TermSubst := fun i => if i = 1 then faceCopy else .var i

private theorem typedFace : CheckedTermSubst L bothEnds bothEnds.types faceExpand where
  target := typedExpand.target
  scopeProof := by
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | n + 3 => omega
  imageTyping := by
    intro i T h
    have v := first.assumeFace (φ := face) rfl
    have w := v.assumeFace (φ := left) rfl
    match i with
    | 0 =>
      cases h
      exact second.assumeFace (φ := face) rfl
    | 1 =>
      cases h
      exact .recOr (form.assumeFace (φ := face) rfl) w (v.assumeFace (φ := right) rfl)
        (.termRefl (w.assumeFace (φ := right) rfl)) (.assume (.head _))
    | 2 =>
      cases h
      exact .var (A := U) (i := 2) v.checkedContext rfl
    | n + 3 => cases h

private theorem shiftSends {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (q : B.1 ⟶ HorizontalEnds.Bit) :
    LocalBranches.Sends B B Z (shiftEnds.pull q) (faceExpand.reindexCube shift) (𝟙 B.1) := by
  have g : Geometry (endPoints.pull q) (𝟙 B.1) left right (endpoints.pullbackCover q) :=
    ⟨namesLeft.pull (endpoints.comparison q).leftExact,
      namesRight.pull (endpoints.comparison q).rightExact⟩
  have base := LocalBranches.sends_rename (q := endPoints.pull q) (T := Z) (Renames.refl B)
  intro i v e
  by_cases h : i = 1
  · subst i
    have r := (shiftRows (B := B) q).read_eq (T := Z.reindex (𝟙 B.1)) (e := faceCopy)
      (n := 3) rfl (𝟙 B.1)
    exact r.trans (LocalBranches.repeat_read g (base e))
  · rw [TermSubst.reindexCube, faceExpand, ite_eq_right h]
    exact LocalBranches.sends_rename (q := shiftEnds.pull q) (T := Z) (Renames.refl B) e

example : faceExpand.reindexCube shift 1 ≠ faceExpand 1 := by decide

private abbrev termFirst := (outer.substTerm bothEnds.cubes faceExpand).substCube shift
private abbrev cubeFirst :=
  (outer.substCube shift).substTerm shifted.cubes (faceExpand.reindexCube shift)

example :
    Derivable L (.hasType shifted termFirst A) ∧ Derivable L (.hasType shifted cubeFirst A) ∧
    ∃ v : Section (ordinalSplit μ) (X₀),
      LocalBranches.read (G₀) (X₀) (p₀) (𝟙 (G₀).1) outer = some v ∧
      LocalBranches.read (G₀) ((X₀).reindex (𝟙 (G₀).1)) (shiftEnds.pull F.toBase)
        (𝟙 (G₀).1) termFirst = some ((ordinalComprehension μ).reindex (𝟙 (G₀).1) v) ∧
      LocalBranches.read (G₀) ((X₀).reindex (𝟙 (G₀).1)) (shiftEnds.pull F.toBase)
        (𝟙 (G₀).1) cubeFirst = some ((ordinalComprehension μ).reindex (𝟙 (G₀).1) v) :=
  (concrete K F).mixed (θ := shift) (q := shiftEnds.pull F.toBase) (τ := 𝟙 (G₀).1)
    typedFace F.depth rfl (shiftRows (B := G₀) F.toBase)
    (shiftSends (B := G₀) (Z := X₀) F.toBase)

example : termFirst ≠ outer.substTerm bothEnds.cubes faceExpand := by decide

-- Retaining guard index zero now inspects the *new* coordinate.
-- It spuriously permits the left-only subterm on the whole test.
private theorem stale {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {v : Section (ordinalSplit μ) Z} (q : B.1 ⟶ HorizontalEnds.Bit)
    (s : HorizontalEnds.Bit ⟶ B.1) (h : s ≫ q = 𝟙 _)
    (slot : Substitution.slot B 1 = some ⟨Z, v⟩) :
    LocalBranches.read B Z (shiftEnds.pull q) (𝟙 B.1) inner = some v ∧
    LocalBranches.read B Z (shiftEnds.pull q) (𝟙 B.1) (inner.substCube shift) = none := by
  have all : Names ((shiftEnds.pull q).pull (𝟙 B.1)) left (𝟙 B.1) := by
    intro m n w
    exact ⟨fun _ => rfl, fun _ => ⟨⟨w, rfl⟩⟩⟩
  have geo : Geometry (shiftEnds.pull q) (𝟙 B.1) left left (total B.1) := ⟨all, all⟩
  constructor
  · apply LocalBranches.repeat_read geo
    change LocalBranches.read B Z (shiftEnds.pull q) (𝟙 B.1) (.var 1) = _
    rw [LocalBranches.read, slot, Option.bind_some, check_ok]
    apply congrArg some
    apply Subtype.ext
    exact Category.id_comp _
  · exact ((shiftRows (B := B) q).read_eq (T := Z) (e := inner) (n := 3) rfl (𝟙 B.1)).trans
      (noGlobal (B := B) Z q s h)

example :
    ∃ v, LocalBranches.read (G₀) (X₀) (shiftEnds.pull F.toBase) (𝟙 (G₀).1) inner = some v ∧
    LocalBranches.read (G₀) (X₀) (shiftEnds.pull F.toBase) (𝟙 (G₀).1) (inner.substCube shift) =
      none := by
  have i := F.lookup 1
  rw [lookup_x] at i
  refine ⟨_, stale (B := G₀) (Z := X₀)
    (v := (ordinalComprehension μ).reindex F.map (IntervalTelescope.older K))
    F.toBase (IntervalBoundary.onFace K false true ≫ PrefixFace.lift K F) ?_ i⟩
  rw [← PrefixFace.overFace_vertex, Category.assoc, ← Category.assoc (PrefixFace.lift _ _),
    PrefixFace.lift_overFace, Category.id_comp, IntervalBoundary.onFace_vertex]

-- Both raw keys live in one interpretation. The added key evaluates its
-- ordinary types in the same telescope, with no preinstalled term results.
private def charts (a b : Atlas μ) : Atlas μ where
  points δ := if δ = shifted then b.points δ else a.points δ
  covers δ := if δ = shifted then b.covers δ else a.covers δ

private def freshOps : LocalOps (G₀) where
  ty := Formation.evaluate (L := L) K large shifted.types (G₀)
  term _ _ := none
  hom _ _ _ := none

private def twoKeys : Program μ := fun δ =>
  if δ = shifted then some ⟨G₀, freshOps K F large⟩ else PrefixFace.program K F large δ

private theorem different : bothEnds ≠ shifted := by decide

private theorem selectedOld :
    Selected L (twoKeys K F large) bothEnds (PrefixFace.ops K F large) := by
  have s := PrefixFace.select K F large
  exact ⟨by rw [twoKeys, ite_eq_right different]; exact s.found, s.checked, s.depth⟩

private theorem selectedNew :
    Selected L (twoKeys K F large) shifted (freshOps K F large) :=
  ⟨by rw [twoKeys, ite_eq_left rfl], (IntervalObstruction.boundary.substCube shift).checkedContext,
    F.depth⟩

private def BothOrders (J : PartialInterpretation (ordinary μ) L) (a : Atlas μ) : Prop :=
  let M := LocalBranches.model J a
  M.Valid (.hasType bothEnds outer A) ∧
  M.Valid (.hasType shifted termFirst A) ∧ M.Valid (.hasType shifted cubeFirst A)

private theorem atKeys {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (q : B.1 ⟶ HorizontalEnds.Bit) (c : Horizontal.Cover B.1)
    (H : OrdinalHierarchy μ L.height) {Q : Program μ} {old new : LocalOps B}
    (s : Selected L Q bothEnds old) (t : Selected L Q shifted new)
    (a : old.ty A = some Z) (b : new.ty A = some Z)
    (m : old.term Z outer = none) (n : new.term Z termFirst = none)
    (d : LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds outer) :
    BothOrders (interpret L H Q) (charts (atCover bothEnds left right B (endPoints.pull q) c)
      (atCover shifted (left.subst shift) (right.subst shift) B (shiftEnds.pull q) c)) := by
  let atlas := charts (atCover bothEnds left right B (endPoints.pull q) c)
    (atCover shifted (left.subst shift) (right.subst shift) B (shiftEnds.pull q) c)
  have p : atlas.points bothEnds B = some (endPoints.pull q) := by
    simp only [atlas, charts, ite_eq_right different]
    exact atPoints (B := B) _ _ _ _
  have p' : atlas.points shifted B = some (shiftEnds.pull q) := by
    simp only [atlas, charts]
    exact atPoints (B := B) _ _ _ _
  have ty : (interpret L H Q).interpType shifted B A = some (Z.reindex (𝟙 B.1)) := by
    rw [RealizedTable.reindex_id]
    exact (t.type (H := H) A).trans b
  have fit : LocalBranches.Compatible (interpret L H Q) B (shiftEnds.pull q)
      (Z.reindex (𝟙 B.1)) termFirst := by
    rw [RealizedTable.reindex_id]
    exact .inl ((t.term (H := H) Z termFirst).trans n)
  have r := d.mixed_valid (θ := shift) (τ := 𝟙 B.1) (q := shiftEnds.pull q)
    (I := interpret L H Q) (atlas := atlas) typedFace rfl (shiftRows (B := B) q)
    (shiftSends (B := B) (Z := Z) q) rfl (s.ready (H := H))
    ((s.type (H := H) A).trans a) p (.inl ((s.term (H := H) Z outer).trans m))
    (t.ready (H := H)) ty p' fit
  exact ⟨r.1, r.2.1, r.2.2.1⟩

example :
    BothOrders (interpret L K (twoKeys K F large))
      (charts (atlas₀) (atCover shifted (left.subst shift) (right.subst shift)
        (G₀) (shiftEnds.pull F.toBase) (endpoints.pullbackCover F.toBase))) :=
  atKeys (B := G₀) (Z := X₀) F.toBase (endpoints.pullbackCover F.toBase) K
    (selectedOld K F large) (selectedNew K F large)
    (PrefixFace.ambient_type K F) (PrefixFace.ambient_type K F) rfl rfl (concrete K F)

open LocalBranches (assign projection)

-- This assignment is computed at every slot, including the universe code.
private theorem assignExpand {B : Tel μ} (p : Points bothEnds B.1) :
    assign B p B.2 (projection B.2) expand = some (𝟙 B.1) := by
  apply (LocalBranches.assign_iff (G := B)).mpr
  refine ⟨Category.id_comp _, ?_⟩
  have all : Names (p.pull (𝟙 B.1)) .top (𝟙 B.1) := by
    intro m n t
    exact ⟨fun _ => trivial, fun _ => ⟨⟨t, rfl⟩⟩⟩
  intro i b e
  obtain ⟨Z,v⟩ := b
  exact expandReads (B := B) (Z := Z) p all e

private theorem compound {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (q : B.1 ⟶ HorizontalEnds.Bit) (depth : B.2.depth = bothEnds.types.length)
    (d : LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds outer) :
    CheckedTermSubst L (bothEnds.withTerm A) bothEnds.types (.single outer) ∧
    ∃ v : Section (ordinalSplit μ) Z,
      assign B (endPoints.pull q) (push B Z).2 (projection B.2) (.single outer) = some v.val ∧
      assign B (endPoints.pull q) (push B Z).2 (projection B.2)
        (fun i => (TermSubst.single outer i).substTerm bothEnds.cubes expand) = some v.val ∧
      assign B (shiftEnds.pull q) (push B Z).2 (projection B.2)
        ((TermSubst.single outer).reindexCube shift) = some v.val := by
  obtain ⟨s, v, _, h, _⟩ := d.single rfl
  refine ⟨s, v, h, ?_, ?_⟩
  · have same : LocalBranches.Tracks (G := B) (F := B) (endPoints.pull q)
        (endPoints.pull q) (𝟙 B.1) := by intro m n w φ; rfl
    have e := LocalBranches.assign_comp (G := push B Z) (F := B) (W := B) h
      (assignExpand (B := B) (endPoints.pull q)) same
    have i := Category.id_comp (projection B.2)
    erw [i, Category.id_comp v.val] at e
    exact e
  · have scope : (TermSubst.single outer).Scoped bothEnds.cubes (push B Z).2.depth B.2.depth := by
      change (TermSubst.single outer).Scoped bothEnds.cubes (B.2.depth + 1) B.2.depth
      rw [depth]
      exact s.scopeProof
    have rows : LocalBranches.CubeRows shift (endPoints.pull q) (shiftEnds.pull q) :=
      shiftRows (B := B) q
    exact (LocalBranches.assign_cube (G := push B Z) (F := B) rows scope _).trans h

example :
    CheckedTermSubst L (bothEnds.withTerm A) bothEnds.types (.single outer) ∧
    ∃ v : Section (ordinalSplit μ) (X₀),
      assign (G₀) (p₀) (push (G₀) (X₀)).2 (projection (G₀).2) (.single outer) = some v.val ∧
      assign (G₀) (p₀) (push (G₀) (X₀)).2 (projection (G₀).2)
        (fun i => (TermSubst.single outer i).substTerm bothEnds.cubes expand) = some v.val ∧
      assign (G₀) (shiftEnds.pull F.toBase) (push (G₀) (X₀)).2 (projection (G₀).2)
        ((TermSubst.single outer).reindexCube shift) = some v.val :=
  compound (B := G₀) (Z := X₀) F.toBase F.depth (concrete K F)

-- The same telescope cannot use the inner branch as a global replacement.
example : assign (G₀) (p₀) (push (G₀) (X₀)).2 (projection (G₀).2) (.single inner) = none := by
  rw [LocalBranches.assign_single]
  have e := noGlobal (B := G₀) (X₀) F.toBase
    (IntervalBoundary.onFace K false true ≫ PrefixFace.lift K F) (by
      rw [← PrefixFace.overFace_vertex, Category.assoc, ← Category.assoc (PrefixFace.lift _ _),
        PrefixFace.lift_overFace, Category.id_comp, IntervalBoundary.onFace_vertex])
  rw [e]
  rfl

-- The overlap in recOrEq uses typed equality on the intersection.
private theorem plain {B : Tel μ} (q : B.1 ⟶ HorizontalEnds.Bit)
    {Z : RealizedTable μ μ B.1} {u v : Section (ordinalSplit μ) Z}
    (i : Substitution.slot B 1 = some ⟨Z, u⟩) (j : Substitution.slot B 0 = some ⟨Z, v⟩) :
    LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds b := by
  have g : Geometry (endPoints.pull q) (𝟙 B.1) left right (endpoints.pullbackCover q) :=
    ⟨namesLeft.pull (endpoints.comparison q).leftExact,
      namesRight.pull (endpoints.comparison q).rightExact⟩
  obtain ⟨c, hit⟩ := LocalBranches.choose g
  have a := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have w := second.assumeFace (φ := face) rfl
  have leftBoth := a.assumeFace (φ := right) rfl
  have rightBoth := (w.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl
  have empty : TopeEntails Γ.cubes (((bothEnds.withFace left).withFace right).topes) .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  exact .joinEq (form.assumeFace (φ := face) rfl) hit
    (.var (v := u) (i := 1) a i) (.var (v := v) (i := 0) (w.assumeFace (φ := right) rfl) j)
    rfl (fun _ _ z => (endPoints.pull q).ok z)
    (.step leftBoth rightBoth (.absurd leftBoth rightBoth empty)) (.assume (.head _))

-- Compare the nested join with the old, occupied boundary. On the left
-- transitivity passes through inner, which cannot be read globally.
private theorem piecewise {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (q : B.1 ⟶ HorizontalEnds.Bit)
    (a : LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds outer)
    (d : LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds b) :
    LocalBranches.Equality B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds outer b := by
  let c := endpoints.pullbackCover q
  have g : Geometry (endPoints.pull q) (𝟙 B.1) left right c :=
    ⟨namesLeft.pull (endpoints.comparison q).leftExact,
      namesRight.pull (endpoints.comparison q).rightExact⟩
  obtain ⟨oa, v, h⟩ := a.sound
  have ob := d.sound.1
  have parts := LocalBranches.split_named h g
  refine .cover oa ob g ?_ ?_ (.assume (.head _))
  · have i := inner_typed
    have x₀ := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
    have x₁ := x₀.assumeFace (φ := left) rfl
    have ol := oa.assumeFace (φ := left) rfl
    have bl := ob.assumeFace (φ := left) rfl
    have l : TopeEntails Γ.cubes (bothEnds.withFace left).topes left := .assume (.head _)
    have f : Names ((endPoints.pull q).pull (c.i ≫ 𝟙 B.1)) left (𝟙 c.U) := by
      intro m n z
      exact ⟨fun _ => (g.1 _).mp ⟨⟨z, rfl⟩⟩, fun _ => ⟨⟨z, rfl⟩⟩⟩
    exact .trans (.step ol i (.left ol (i.assumeFace (φ := left) rfl) l))
      (.trans (.step i x₀ (.left i x₁ l)) (.symm (.step bl x₀ (.left bl x₁ l)))
        (Option.isSome_iff_exists.mpr ⟨_, LocalBranches.betaLeft parts.1 f⟩))
      (Option.isSome_iff_exists.mpr ⟨_, parts.1⟩)
  · have y₀ := (second.assumeFace (φ := face) rfl).assumeFace (φ := right) rfl
    have y₁ := y₀.assumeFace (φ := right) rfl
    have or' := oa.assumeFace (φ := right) rfl
    have br := ob.assumeFace (φ := right) rfl
    have r : TopeEntails Γ.cubes (bothEnds.withFace right).topes right := .assume (.head _)
    exact .trans (.step or' y₀ (.right or' y₁ r)) (.symm (.step br y₀ (.right br y₁ r)))
      (Option.isSome_iff_exists.mpr ⟨_, parts.2⟩)

private theorem compareBoth {B : Tel μ} {Z : RealizedTable μ μ B.1}
    (q : B.1 ⟶ HorizontalEnds.Bit)
    (H : OrdinalHierarchy μ L.height) {Q : Program μ} {ops : LocalOps B}
    (s : Selected L Q bothEnds ops) (ty : ops.ty A = some Z)
    (miss : ops.term Z outer = none)
    (old : (interpret L H Q).interpOtherTerm bothEnds B Z b =
      LocalBranches.read B Z (endPoints.pull q) (𝟙 B.1) b)
    (a : LocalBranches.Rule B Z (endPoints.pull q) L A (𝟙 B.1) bothEnds outer)
    {u v : Section (ordinalSplit μ) Z}
    (i : Substitution.slot B 1 = some ⟨Z, u⟩) (j : Substitution.slot B 0 = some ⟨Z, v⟩) :
    Derivable L (.termEq bothEnds outer b A) ∧
    (LocalBranches.model (interpret L H Q)
      (atCover bothEnds left right B (endPoints.pull q) (endpoints.pullbackCover q))).Valid
        (.termEq bothEnds outer b A) := by
  have d := plain (B := B) (Z := Z) (u := u) (v := v) q i j
  have e := piecewise (B := B) (Z := Z) q a d
  have r := e.valid (I := interpret L H Q)
    (atlas := atCover bothEnds left right B (endPoints.pull q) (endpoints.pullbackCover q))
    a d rfl (s.ready (H := H)) ((s.type (H := H) A).trans ty)
    (atPoints (B := B) (endPoints.pull q) left right (endpoints.pullbackCover q))
    (.inl ((s.term (H := H) Z outer).trans miss)) (.inr old)
  exact ⟨r.1, r.2.1⟩

private theorem eqAtPrefix :
    Derivable L (.termEq bothEnds outer b A) ∧
    (LocalBranches.model (I₀) (atlas₀)).Valid (.termEq bothEnds outer b A) := by
  have i := F.lookup 1
  have j := F.lookup 0
  rw [lookup_x] at i
  rw [lookup_y] at j
  exact compareBoth (B := G₀) (Z := X₀) F.toBase K (PrefixFace.select K F large)
    (PrefixFace.ambient_type K F) rfl (installedAgreement K F large) (concrete K F)
    (u := (ordinalComprehension μ).reindex F.map (IntervalTelescope.older K))
    (v := (ordinalComprehension μ).reindex F.map (IntervalTelescope.newest K)) i j

private def Together (W : World μ L) (a : Atlas μ) (D : BisimplicialSet.{0}) : Prop :=
  let M := LocalBranches.shared W a
  ¬ (Weakened.model W).Valid (.hasType bothEnds outer A) ∧
  M.Valid (.hasType bothEnds outer A) ∧ M.Valid (.termEq bothEnds outer b A) ∧
  M.Valid Mounted.Case.boundary.raw ∧ M.Valid (Mounted.Case.beta D).raw

private theorem onWorld {W : World μ L} {D : BisimplicialSet.{0}}
    (tower : W.H = K) (hit : W.charts bothEnds = PrefixFace.program K F large bothEnds)
    (boundary : Mounted.Proof W .boundary) (beta : Mounted.Proof W (.beta D)) :
    Together W (atlas₀) D := by
  have s := PrefixFace.select K F large
  have old := LocalBranches.missingAt (W := W) (G := G₀) (T := X₀)
    (γ := bothEnds) (Q := PrefixFace.program K F large) (φ := left) (ψ := right) (x := inner)
    (y := y) (A := A) hit s (PrefixFace.ambient_type K F) rfl
  have ok := atChart (B := G₀) (Z := X₀) (p₀) (endpoints.pullbackCover F.toBase)
    left right inner y A W.H s (PrefixFace.ambient_type K F) rfl (concrete K F)
  have eq : (LocalBranches.model (interpret L W.H (PrefixFace.program K F large))
      (atlas₀)).Valid (.termEq bothEnds outer b A) := by
    rw [tower]
    exact (eqAtPrefix K F large).2
  exact ⟨old, LocalBranches.atChart (W := W) (G := G₀)
    (Q := PrefixFace.program K F large) (atlas := atlas₀)
    (j := .hasType bothEnds outer A) hit s ok.2,
    LocalBranches.atChart (W := W) (G := G₀) (Q := PrefixFace.program K F large)
      (atlas := atlas₀) (j := .termEq bothEnds outer b A) hit s eq,
    (LocalBranches.mounted (atlas := atlas₀) boundary).2.1,
    (LocalBranches.mounted (atlas := atlas₀) beta).2.1⟩

private def endpointAtlas : Atlas μ := atlas₀

example (D : BisimplicialSet.{0}) :
    Together (Mounted.replay K large D) (endpointAtlas K (PrefixFace.changeBase K)) D := by
  apply onWorld K (PrefixFace.changeBase K) large
  · rfl
  · simp only [Mounted.replay, ite_true]
  · exact (Mounted.interval K large D).2
  · exact (Mounted.pointed K large D).2

-- The same checked substitution and chart data at the source. With
-- another ready context a local assignment need no longer be Stable.
private def localAtlas (B : Tel μ) :=
  atCover bothEnds .top .top B (fixedLeft B.1) (total B.1)

private theorem allImages (B : Tel μ) :
    LocalBranches.Images B B (fixedLeft B.1) expand (𝟙 B.1) :=
  ((LocalBranches.assign_iff (G := B)).mp (assignExpand (B := B) (fixedLeft B.1))).2

private theorem good {B : Tel μ} {J : PartialInterpretation (ordinary μ) L}
    (cmp : J.comprehension = ordinalComprehension μ)
    (unique : ∀ ⦃γ W⦄, J.ContextReady γ W → γ = bothEnds ∧ W = B)
    (miss : ∀ (T : RealizedTable μ μ B.1) η, J.interpOtherTerm bothEnds B T (duplicate.renameTerm η) = none) :
    Replaces (LocalBranches.model J (localAtlas B)) B B expand (𝟙 B.1) := by
  apply (allImages B).replaces cmp
  intro i b _
  by_cases h : i = 1
  · subst i
    intro W η τ _ γ ok
    obtain ⟨hg, hw⟩ := unique ok
    subst γ W
    refine ⟨fixedLeft B.1, atPoints (B := B) _ _ _ _, fun _ _ _ _ => Iff.rfl, .inl ?_⟩
    exact miss _ η
  · rw [expand, ite_eq_right h]
    trivial

private theorem oldStable :
    Replaces (LocalBranches.model (I₀) (localAtlas (G₀))) (G₀) (G₀) expand (𝟙 (G₀).1) := by
  refine good (B := G₀) (J := I₀) rfl ?_ ?_
  · intro γ W ok
    have e := ok.1
    change (PrefixFace.program K F large γ).map Sigma.fst = some W at e
    rw [PrefixFace.program] at e
    split at e
    · exact ⟨by assumption, (Option.some.inj e).symm⟩
    · cases e
  · intro T η
    apply ((PrefixFace.select K F large).term (H := K) T (duplicate.renameTerm η)).trans
    rfl

private theorem cannotReplace {B : Tel μ} {J : PartialInterpretation (ordinary μ) L}
    {δ : Context} (ne : bothEnds ≠ δ) (s : J.ContextReady δ B) (miss : ∀ T : RealizedTable μ μ B.1, J.interpOtherTerm δ B T duplicate = none)
    {b : Substitution.Entry μ B.1} (slot₁ : slot B 1 = some b) :
    ¬ Replaces (LocalBranches.model J (localAtlas B)) B B expand (𝟙 B.1) := by
  intro h
  have v := (h slot₁).here (ctx := δ) s
  rw [pull_id] at v
  change LocalBranches.later J (localAtlas B) δ B b.1 duplicate = some b.2 at v
  have absent : (localAtlas B).points δ B = none := by
    simp [localAtlas, atCover, ne]
  rw [LocalBranches.later, miss b.1, absent] at v
  cases v

private theorem badReady {B : Tel μ} {J : PartialInterpretation (ordinary μ) L}
    {δ : Context} (ne : bothEnds ≠ δ) (depth : 1 < δ.types.length)
    (s : J.ContextReady δ B)
    (miss : ∀ T : RealizedTable μ μ B.1, J.interpOtherTerm δ B T duplicate = none) :
    ¬ Replaces (LocalBranches.model J (localAtlas B)) B B expand (𝟙 B.1) := by
  have live : (slot B 1).isSome = true := by
    have d : B.2.depth = δ.types.length := s.2.2
    rw [LocalBranches.slot_isSome, d, decide_eq_true depth]
  obtain ⟨b, h⟩ := Option.isSome_iff_exists.mp live
  exact cannotReplace ne s miss h

private theorem silentKey {B : Tel μ} {Q : Program μ} {ops : LocalOps B}
    {δ : Context} (ne : bothEnds ≠ δ) (depth : 1 < δ.types.length)
    (s : Selected L Q δ ops) (miss : ∀ T, ops.term T duplicate = none) :
    ¬ Replaces (LocalBranches.model (interpret L K Q) (localAtlas B)) B B expand (𝟙 B.1) := by
  have ready := s.ready (H := K)
  have values := s.term (H := K)
  exact badReady (B := B) (J := interpret L K Q) ne depth ready
    (fun T => (values T duplicate).trans (miss T))

example :
    CheckedTermSubst L bothEnds bothEnds.types expand ∧
    assign (G₀) (fixedLeft (G₀).1) (G₀).2 (projection (G₀).2) expand = some (𝟙 (G₀).1) ∧
    Replaces (LocalBranches.model (I₀) (localAtlas (G₀))) (G₀) (G₀) expand (𝟙 (G₀).1) ∧
    ¬ Replaces (LocalBranches.model (interpret L K (twoKeys K F large)) (localAtlas (G₀)))
      (G₀) (G₀) expand (𝟙 (G₀).1) := by
  exact ⟨typedExpand, assignExpand (B := G₀) _, oldStable K F large,
    silentKey K (B := G₀) different (by decide) (selectedNew K F large) (fun _ => rfl)⟩

-- The fresh cube shifts the guards, and the new term binder shifts the variable.
private def Lifted (B : Tel μ) (q : B.1 ⟶ HorizontalEnds.Bit)
    (Z : RealizedTable μ μ B.1) : Prop :=
    let W := push B (Z.reindex (𝟙 B.1))
    let m := (ordinalComprehension μ).square (𝟙 B.1) Z
    let r := LocalBranches.weakenPoints (G := B) (shiftEnds.pull q) A (Z.reindex (𝟙 B.1))
    let f := (Z.reindex (𝟙 B.1)).display.proj ≫ projection B.2
    CheckedTermSubst L (shifted.withTerm A) ((.id, A) :: shifted.types)
      (faceExpand.reindexCube shift).lift ∧
    assign W r (push B Z).2 f (faceExpand.reindexCube shift).lift = some m.map ∧
    assign W r (push B Z).2 f (faceExpand.lift.reindexCube shift) = some m.map

private theorem liftFace {B : Tel μ} (q : B.1 ⟶ HorizontalEnds.Bit)
    (depth : B.2.depth = bothEnds.types.length) (Z : RealizedTable μ μ B.1) :
    Lifted B q Z := by
  have s : assign B (shiftEnds.pull q) B.2 (projection B.2) (faceExpand.reindexCube shift) =
      some (𝟙 B.1) := by
    apply (LocalBranches.assign_iff (G := B)).mpr
    refine ⟨Category.id_comp _, ?_⟩
    intro i b e
    obtain ⟨T,v⟩ := b
    exact shiftSends (B := B) (Z := T) q e
  have sc := typedFace.scopeProof
  rw [← depth] at sc
  have h := (LocalBranches.assign_cube (G := B) (F := B) (shiftRows (B := B) q)
    sc (projection B.2)).symm.trans s
  exact LocalBranches.assign_lift_cube (G := B) (F := B) (A := A) (l := .zero)
    typedFace (form.assumeFace (φ := face) rfl) rfl depth (shiftRows (B := B) q) h Z

example : (PrefixFace.ops K F large).ty A = some (X₀) ∧
    Lifted (G₀) F.toBase (X₀) :=
  ⟨PrefixFace.ambient_type K F, liftFace (B := G₀) F.toBase F.depth (X₀)⟩

example : (faceExpand.reindexCube shift).lift 2 =
    .recOr (left.subst shift) (.var 2) (right.subst shift) (.var 2) := rfl

example : (faceExpand.reindexCube shift).lift 2 ≠ faceExpand.reindexCube shift 1 := by decide

-- Corrupt only the new slot. Keeping all older images cannot compensate
-- for a variable beyond the end of the extended telescope.
example {B : Tel μ} {Z : RealizedTable μ μ B.1} {δ : Context}
    (p : Points δ B.1) (f : B.1 ⟶ LocalBranches.origin B.2) (ρ : TermSubst) :
    assign B p (push B Z).2 f (Substitution.cons (.var B.2.depth) ρ) = none := by
  have bad : slot B B.2.depth = none := by
    have h := LocalBranches.slot_isSome B B.2.depth
    cases e : slot B B.2.depth with
    | none => rfl
    | some w => simp [e] at h
  simp [push, LocalBranches.assign, Substitution.cons, LocalBranches.read, bad]
  intro _ _ _ h
  cases h

private theorem onlyCode {i : Nat} {l : Level}
    (h : bothEnds.types[i]? = some (.id, Expr.univ l)) : i = 2 ∧ l = .zero := by
  change [(Modality.id, Expr.var 1), (Modality.id, Expr.var 0), (Modality.id, Expr.univ .zero)][i]? =
    some (Modality.id, Expr.univ l) at h
  match i with
  | 0 | 1 => cases h
  | 2 => exact ⟨rfl, (Expr.univ.inj (congrArg Prod.snd (Option.some.inj h))).symm⟩
  | n + 3 => cases h

private theorem prefixCodes : Slots L K bothEnds.types (G₀) := by
  intro i l h
  obtain ⟨rfl, rfl⟩ := onlyCode h
  exact ⟨PrefixFace.slot K F⟩

private theorem preservesCodes : CodeImages L bothEnds.types bothEnds.types expand := by
  intro i l h
  obtain ⟨rfl, rfl⟩ := onlyCode h
  exact (PrincipalLevel.var (i := 2) (Γ := bothEnds.types) rfl).universeType zero

-- Use the computed table at the actual code variable.
example :
    CheckedTermSubst L (bothEnds.withTerm A) ((.id, A) :: bothEnds.types) expand.lift ∧
    assign (push (G₀) ((X₀).reindex (𝟙 (G₀).1)))
      (LocalBranches.weakenPoints (G := G₀) (p₀) A ((X₀).reindex (𝟙 (G₀).1)))
      (push (G₀) (X₀)).2 (((X₀).reindex (𝟙 (G₀).1)).display.proj ≫ projection (G₀).2)
      expand.lift = some ((ordinalComprehension μ).square (𝟙 (G₀).1) (X₀)).map := by
  have d : Form (L := L) K bothEnds.types A .zero :=
    .basic ((PrincipalLevel.var (i := 2) rfl).universeType zero)
  have slots : Slots L K bothEnds.types (G₀) := prefixCodes K F
  obtain ⟨_, raw, _, T, _, e, _, h⟩ := LocalBranches.assign_binder (G := G₀) (F := G₀)
    (γ := bothEnds) (Δ := bothEnds.types) (p := p₀) large typedExpand d slots slots preservesCodes (assignExpand (B := G₀) (p₀))
  have he : Formation.evaluate (L := L) K large bothEnds.types (G₀) A = some (X₀) :=
    PrefixFace.ambient_type K F
  have ht := Option.some.inj (e.symm.trans he)
  subst T
  exact ⟨raw, h⟩

private def wrapCodes : TermSubst := fun i => .recOr .top (.var i) .top (.var i)

-- All slots can be read even though formation does not evaluate a join as a code.
example :
    assign (G₀) (p₀) (G₀).2 (projection (G₀).2) wrapCodes = some (𝟙 (G₀).1) ∧
    ¬ CodeImages L bothEnds.types bothEnds.types wrapCodes ∧
    evalType L K bothEnds.types (G₀) (A.substTerm bothEnds.cubes wrapCodes) = none := by
  refine ⟨(LocalBranches.assign_iff (G := G₀)).mpr ⟨Category.id_comp _, ?_⟩, ?_, rfl⟩
  · have top : Names ((p₀).pull (𝟙 (G₀).1)) .top (𝟙 (G₀).1) := by
      intro m n t
      exact ⟨fun _ => trivial, fun _ => ⟨⟨t, rfl⟩⟩⟩
    have g : Geometry (p₀) (𝟙 (G₀).1) .top .top (total (G₀).1) := ⟨top, top⟩
    intro i b e
    exact LocalBranches.repeat_read g
      (LocalBranches.Images.rename (q := p₀) (Renames.refl (G₀)) e)
  · intro c
    obtain ⟨_, p, _⟩ := c (i := 2) (k := .zero) rfl
    cases p

private def FormedPair (J : PartialInterpretation (ordinary μ) L) : Prop :=
  Derivable L (.termEq bothEnds duplicate x A) ∧ J.Valid (.termEq bothEnds duplicate x A) ∧
  Derivable L (.termEq bothEnds nestedCopy duplicate A) ∧
  J.Valid (.termEq bothEnds nestedCopy duplicate A)

private theorem toPair {J : PartialInterpretation (ordinary μ) L}
    (raw : Derivable L (.termEq bothEnds duplicate x A))
    (v : J.Valid (.termEq bothEnds duplicate x A))
    (r : Derivable L ((Judgment.termEq bothEnds duplicate x A).substTerm bothEnds.types expand))
    (w : J.Valid ((Judgment.termEq bothEnds duplicate x A).substTerm bothEnds.types expand)) :
    FormedPair J := by
  have e : (Judgment.termEq bothEnds duplicate x A).substTerm bothEnds.types expand =
      .termEq bothEnds nestedCopy duplicate A := rfl
  rw [e] at r w
  exact ⟨raw, v, r, w⟩

private theorem atTelescope {B : Tel μ} {Z : RealizedTable μ μ B.1}
    {v : Section (ordinalSplit μ) Z} {l : Level}
    (p : Points bothEnds B.1) {a : Atlas μ} (points : a.points bothEnds B = some p)
    (ctx : Formation.telescope (L := L) K large (base bothEnds.cubes bothEnds.topes)
      bothEnds.types = some B)
    (src : Form (L := L) K bothEnds.types A l)
    (ty : Formation.evaluate (L := L) K large bothEnds.types B A = some Z)
    (slot : Substitution.slot B 1 = some ⟨Z, v⟩) :
    FormedPair (LocalBranches.model (Formation.model (L := L) K large base) a) := by
  obtain ⟨_, step, rules, vx⟩ := dupData (B := B) (Z := Z) (v := v) p slot
  have d : LocalBranches.Equality B Z p L A (𝟙 B.1) bothEnds duplicate x :=
    .step rules.sound.1 vx.sound.1 step
  have track : LocalBranches.Tracks (G := B) (F := B) p p (𝟙 B.1) := fun _ _ _ _ => Iff.rfl
  have telB : Telescope (L := L) K bothEnds.types := tel K
  have ok := LocalBranches.Equality.formation (L := L) (f := projection B.2)
    (p := p) (x := duplicate) (y := x) (A := A) (l := l) (γ := bothEnds) (G := B) (T := Z) (H := K) (large := large) (base := base)
    (Δ := bothEnds.types) (F := B) (q := p) (atlas := a) (ρ := expand) (τ := 𝟙 B.1) d rules
    vx telB telB ctx ctx src ty
    typedExpand preservesCodes points points (assignExpand (B := B) p) track
  exact toPair (J := LocalBranches.model (Formation.model (L := L) K large base) a)
    ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1

example :
    ∃ B : Tel μ,
      Formation.telescope (L := L) K large (base bothEnds.cubes bothEnds.topes) bothEnds.types =
        some B ∧
      FormedPair (LocalBranches.model (Formation.model (L := L) K large base) (localAtlas B)) := by
  obtain ⟨B, e, _, _, vars⟩ := (tel K).compute (hμ := large) (base bothEnds.cubes bothEnds.topes)
  obtain ⟨l, ⟨Z, v⟩, src, ty, hit⟩ := vars (i := 1) (A := .var 0) rfl
  exact ⟨B, e, atTelescope K large (B := B) (Z := Z) (v := v) (l := l)
    (fixedLeft B.1) (atPoints (B := B) _ _ _ _) e src ty hit⟩

end
end LocalControls

open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Horizontal

-- An earlier substitution can interpret a lower universe. Such a value
-- alone cannot justify a read by the variable/recOr evaluator.
example {μ : Cardinal.{0}} {L : UniverseLimits} (K : OrdinalHierarchy μ L.height)
    {δ : Context} {B : Tel μ} (p : Points δ B.1)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{0}) {l k : Level}
    (hl : L.Allows l) (hk : L.Allows k) (lt : index L l hl < index L k hk) :
    let Z := (K.family (index L k hk)).U B.1
    let a := TermSubst.single (.univ l)
    Replaces (initial L K base) (push B Z) B a (K.lower lt B.1).val ∧
    LocalBranches.assign B p (push B Z).2 (LocalBranches.projection B.2) a = none := by
  refine ⟨(lower_stable (H := K) (base := base) B hl hk lt).single rfl, ?_⟩
  rw [LocalBranches.assign_single]
  rfl
