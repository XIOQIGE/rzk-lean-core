import RzkBridge.DirectGluing
import RzkBridge.IntervalObstruction

open CategoryTheory RzkCore Semantics RzkBridge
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

-- Pull back both endpoint inclusions along the actual three-variable
-- projection to the two-point base.
example : ∃ (G : Tel μ) (q : G.1 ⟶ HorizontalEnds.Bit),
    Projects HorizontalEnds.Bit G q ∧
    let atlas := atCover bothEnds left right G (endpoints.pullbackCover q)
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
  exact ⟨G, q, proj, rule.sound (placed_at e overlap)⟩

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

private def topAtlas : Atlas μ := fun _ G φ ψ =>
  if φ = .top ∧ ψ = .top then some (total G.1) else none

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
  refine ⟨total G.1, by simp [topAtlas], .equal ?_⟩
  exact .piBeta (code K 2 rfl) (code K 3 rfl) (.var (A := A) (i := 0) rfl)
    (typed_x K) rfl (by intro l e; cases e) rfl (by intro _ _ _; trivial) (by trivial)

example :
    let j := Judgment.hasType Γ (.recOr .top redex .top x) A
    Derivable L j ∧ (Horizontal.model (L := L) K hμ labelsAt topAtlas base).Valid j :=
  (topRule K).sound (onTop K hμ)


private theorem totalChange : Respects (μ := μ) topAtlas topAtlas Γ .top .top := by
  intro G F τ c _ e
  simp [topAtlas] at e
  subst c
  exact ⟨total F.1, by simp [topAtlas], ⟨⟨τ, τ, Category.id_comp _ |>.trans (Category.comp_id _).symm,
    Category.id_comp _ |>.trans (Category.comp_id _).symm⟩⟩⟩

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
    (by simp [topAtlas, concrete]) (lookup_x K) (lookup_y K)
  have impossible : none = some s := (q.trans (combine_none _ _ bad)).symm.trans den
  cases impossible

end
