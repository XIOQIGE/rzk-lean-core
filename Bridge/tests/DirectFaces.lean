import RzkBridge.DirectBinder
import RzkBridge.DirectNested
import RzkBridge.DirectFaces

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.IntervalObstruction

noncomputable section
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
private def hints : Terms.Hints := fun _ _ => none

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil
    (.basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)))
    (.basic ((PrincipalLevel.var (i := 0) (l := .zero) rfl).universeType zero)))
    (.basic ((PrincipalLevel.var (i := 1) (l := .zero) rfl).universeType zero))

private theorem formA : Form (L := L) K Γ.types A .zero :=
  .basic ((PrincipalLevel.var (i := 2) (l := .zero) rfl).universeType zero)

private theorem rule :
    Restricted.Rule (L := L) K hμ hints (Shapes.faces (L := L) K hμ) Shapes.base Γ A face b .zero := by
  refine Shapes.restriction (L := L) (γ := Γ) (φ := face) (A := A) (x := b) (tel K) rfl rfl (formA K) ?_
  have r : Horizontal.Rule (L := L) K hints (Γ.withFace face) left right x y A .zero :=
    ⟨tel K, rfl, formA K, .var (A := .var 0) (i := 1) rfl,
      .var (A := .var 1) (i := 0) rfl, rfl, rfl, .assume (.head _)⟩
  refine Shapes.paste r (.inr ?_)
  exact verifyTopeCert_sound
    (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl

private theorem interval :
    let J := Shapes.restricted (L := L) K hμ hints
    let t := Judgment.isType Γ T .zero
    let u := Judgment.subType Γ T A (.lam T (.var 0))
    (Derivable L t ∧ J.Valid t) ∧ (Derivable L u ∧ J.Valid u) :=
  (rule K hμ).sound

private def bad := Expr.recOr left (.var 3) right y

-- The same cover is still selected. Reading slot three fails on the actual face.
private theorem wrongSlot {G : Tel μ}
    (e : Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types = some G) :
    let cuts := Shapes.faces (L := L) K hμ
    ∃ (c : Restricted.Cut (Shapes.atlas μ) Γ G face) (C : Horizontal.Cover c.F.1),
      cuts Γ G face = some c ∧
      Horizontal.select (Shapes.atlas μ) (Γ.withFace face) c.F left right = some C ∧
      (Restricted.build (L := L) K hμ hints cuts Shapes.base Γ G A face b).isSome = true ∧
      Restricted.build (L := L) K hμ hints cuts Shapes.base Γ G A face bad = none ∧
      Nested.resolve (L := L) K hμ hints Γ G A face bad = none ∧
      Binder.program (L := L) K hμ hints (Γ.withTerm (.restrict A face bad)) = none := by
  obtain ⟨_, c, X, _, _, hit, ty, _, good, f, _⟩ := (rule K hμ).compute e
  obtain ⟨p, s, _⟩ := c.target
  obtain ⟨C, sel, _⟩ := Shapes.selects (G := c.F) (γ := Γ.withFace face)
    (φ := left) (ψ := right) s (.assume (.head _))
  refine ⟨c, C, hit, sel, by rw [good]; rfl, ?_⟩
  obtain ⟨F, k, dep, _⟩ := (tel K).compute (hμ := hμ) (Shapes.base Γ.cubes (face :: Γ.topes))
  have same := Option.some.inj (k.symm.trans f)
  subst F
  have miss : slot c.F 3 = none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro a ha
    have k : (slot c.F 3).isSome = true := Option.isSome_iff_exists.mpr ⟨a, ha⟩
    rw [LocalBranches.slot_isSome, dep] at k
    contradiction
  have branch : Horizontal.branch (L := L) K hμ hints (Γ.withFace face).types c.F (X.reindex c.i)
      (.var 3) = none := by
    simp only [Horizontal.branch, Terms.run, miss, Option.bind_none]
  have fail : Restricted.boundary (L := L) K hμ hints (Shapes.atlas μ) (Γ.withFace face)
      c.F (X.reindex c.i) bad = none := by
    change Horizontal.evaluateOr (L := L) K hμ hints (Shapes.atlas μ) (Γ.withFace face)
      c.F _ left (.var 3) right y = none
    simp only [Horizontal.evaluateOr, sel, branch, Option.bind_eq_bind, Option.bind_none]
  have old : Restricted.build (L := L) K hμ hints (Shapes.faces (L := L) K hμ) Shapes.base
      Γ G A face bad = none := by
    simp only [Restricted.build, hit, Option.bind_eq_bind, Option.bind_some,
      Projected.keep ty, f, ite_true, fail, Option.bind_none]
  refine ⟨old, ?_⟩
  have badRead : LocalBranches.read c.F (X.reindex c.i) p (𝟙 c.F.1) bad = none := by
    unfold bad
    rw [LocalBranches.read]
    cases LocalBranches.find p (𝟙 c.F.1) left right with
    | none => rfl
    | some d =>
      rw [Option.bind_some, LocalBranches.read, miss]
      rfl
  refine ⟨?_, ?_⟩
  · simp only [Nested.resolve, old, hit, Option.bind_some, ty, f, ite_true, s, badRead, Option.map_none]
    rfl
  · change Binder.add (L := L) K hμ hints Γ A face bad = none
    unfold Binder.add
    simp only [e, Option.bind_some, hit, ty, s, badRead, Option.map_none]

#print axioms wrongSlot

-- The same model retains arbitrary local judgments, including the typed
-- branch comparison, and implements formation and explicit forgetting.
private theorem together :
    let J := Shapes.combined (L := L) K hμ hints
    (∀ j, (Shapes.interpretation (L := L) K hμ).Valid j → J.Valid j) ∧
      J.Valid (.isType Γ T .zero) ∧ J.Valid (.subType Γ T A (.lam T (.var 0))) := by
  have ok := interval K hμ
  exact ⟨fun _ h => Shapes.fromLocal h, Shapes.fromRestricted ok.1.2,
    Shapes.fromRestricted ok.2.2⟩

#print axioms together

#print axioms interval

private def Δ := (Γ.withTerm A).types
private def shift : TermSubst := fun i => .var (i+1)
private def shifted := Expr.restrict (.var 3) face (.recOr left (.var 2) right (.var 1))

private theorem typedShift : CheckedTermSubst L Γ Δ shift where
  target := .extendContext ctx form rfl
  scopeProof := by
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | n + 3 => omega
  imageTyping := by
    intro i B h
    have v : CheckedContext L (Γ.withTerm A) := .extendContext ctx form rfl
    match i with
    | 0 => cases h; exact .var (A := .var 1) (i := 1) v rfl
    | 1 => cases h; exact .var (A := .var 0) (i := 2) v rfl
    | 2 => cases h; exact .var (A := U) (i := 3) v rfl
    | n + 3 => cases h

private theorem weakened :
    let J := Shapes.combined (L := L) K hμ hints
    let j := Judgment.isType (Γ.withTerm A) shifted .zero
    let k := Judgment.subType (Γ.withTerm A) shifted (.var 3) (.lam shifted (.var 0))
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) := by
  obtain ⟨G, e, _, s, _⟩ := (tel K).compute (hμ := hμ) (Shapes.base Γ.cubes Γ.topes)
  obtain ⟨_, Z, a, _⟩ := (formA K).compute (hμ := hμ) s
  have f : Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Δ = some (push G Z) := by
    change (Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types).bind
      (fun B => (evaluate (L := L) K hμ Γ.types B A).map (push B)) = _
    rw [e, Option.bind_some, a, Option.map_some]
  have r := Renames.drop G Z
  have m := Moves.renaming r s (extend_slots s a) (by intro _ _ h; exact h)
  have ok := Shapes.actionSound (rule K hμ) (.extend (tel K) (formA K)) e f
    (by unfold Shapes.dropTo; rw [← Category.assoc]; rfl) m
    (Terms.Images.renaming r) ⟨trivial, trivial⟩ typedShift
  exact ⟨ok.1.2.2, ok.2.2.2⟩

#print axioms weakened

-- This checked substitution has the same target and preserves the universe slot.
-- Its older element is now a join. The ordinary branch reader cannot read it.
private def copy := Expr.recOr .top (.var 2) .top (.var 2)
private def nest : TermSubst := fun i => if i = 1 then copy else shift i
private def nested := Expr.recOr left copy right (.var 1)

private theorem typedNest : CheckedTermSubst L Γ Δ nest where
  target := typedShift.target
  scopeProof := by
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | n + 3 => omega
  imageTyping := by
    intro i B h
    have v : CheckedContext L (Γ.withTerm A) := typedShift.target
    match i with
    | 0 => cases h; exact .var (A := .var 1) (i := 1) v rfl
    | 1 =>
      cases h
      have a : Derivable L (.isType (Γ.withTerm A) (.var 3) .zero) :=
        .typeOfMember (.var (A := U) (i := 3) v rfl) zero
      have z := (Derivable.var (A := .var 0) (i := 2) v rfl).assumeFace (φ := .top) rfl
      exact .recOr a z z (.termRefl (z.assumeFace (φ := .top) rfl)) (.disjIntroL .topIntro)
    | 2 => cases h; exact .var (A := U) (i := 3) v rfl
    | n + 3 => cases h

private theorem nestedFailure (G : Tel μ) :
    Derivable L (.isType (Γ.withTerm A) (.restrict (.var 3) face nested) .zero) ∧
    Restricted.build (L := L) K hμ hints (Shapes.faces (L := L) K hμ) Shapes.base
      (Γ.withTerm A) G (.var 3) face nested = none := by
  refine ⟨formed.substTerm typedNest, ?_⟩
  have fail (F : Tel μ) (Y : RealizedTable μ μ F.1) :
      Restricted.boundary (L := L) K hμ hints (Shapes.atlas μ) ((Γ.withTerm A).withFace face)
        F Y nested = none := by
    change Horizontal.evaluateOr (L := L) K hμ hints (Shapes.atlas μ) ((Γ.withTerm A).withFace face)
      F Y left copy right (.var 1) = none
    unfold Horizontal.evaluateOr
    split <;> rfl
  unfold Restricted.build
  split
  · rfl
  · simp only [Option.bind_eq_bind, fail, Option.bind_none]
    split <;> simp

#print axioms nestedFailure

private def δ := (Γ.withTerm A).withFace face
private def V := Expr.var 3

private theorem deep :
    let J := Nested.model (L := L) K hμ hints
    let R := Expr.restrict V face nested
    let j := Judgment.isType (Γ.withTerm A) R .zero
    let k := Judgment.subType (Γ.withTerm A) R V (.lam R (.var 0))
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) := by
  have src : Telescope (L := L) K Δ := .extend (tel K) (formA K)
  have a : Form (L := L) K Δ V .zero :=
    .basic ((PrincipalLevel.var (i := 3) (l := .zero) rfl).universeType zero)
  refine Nested.ofRule (large := hμ) (γ := Γ.withTerm A) (φ := face) (x := nested)
    hints src rfl a ?_
  intro F Y p f e hit
  obtain ⟨W, t, _, _, vars⟩ := src.compute (hμ := hμ) (Shapes.base δ.cubes δ.topes)
  have same := Option.some.inj (t.symm.trans f)
  subst W
  obtain ⟨_, ⟨Z, u⟩, _, l, i⟩ := vars (i := 2) (A := .var 0) rfl
  obtain ⟨_, ⟨Z', v⟩, _, r, j⟩ := vars (i := 1) (A := .var 1) rfl
  have q : Z = Y := Option.some.inj (l.symm.trans e)
  have q' : Z' = Y := Option.some.inj (r.symm.trans e)
  subst Z Z'
  have ent : TopeEntails δ.cubes δ.topes (.disj left right) := .assume (.head _)
  obtain ⟨c, outer⟩ := Shapes.split (γ := δ) (G := F) hit ent (𝟙 F.1)
  have both : TopeEntails δ.cubes δ.topes (.disj .top .top) := .disjIntroL .topIntro
  obtain ⟨d, inner⟩ := Shapes.split (γ := δ) (G := F) hit both (c.i ≫ 𝟙 F.1)
  have ok : CheckedContext L δ := typedShift.target.assumeFace rfl
  have z : Derivable L (.isType δ V .zero) := .typeOfMember (.var (A := U) (i := 3) ok rfl) zero
  have h := (Derivable.var (A := .var 0) (i := 2) ok rfl).assumeFace (φ := left) rfl
  have k := h.assumeFace (φ := .top) rfl
  have w := Derivable.var (A := .var 1) (i := 1) ok rfl
  have sub : LocalBranches.Rule F Y p L V (c.i ≫ 𝟙 F.1) (δ.withFace left) copy :=
    .join (z.assumeFace (φ := left) rfl) inner
      (.var (v := u) (i := 2) k i) (.var (v := u) (i := 2) k i)
      (.termRefl (k.assumeFace (φ := .top) rfl)) (.refl _) (.disjIntroL .topIntro)
  have empty : TopeEntails δ.cubes ((δ.withFace left).withFace right).topes .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  exact .ofConversion z rfl (fun _ _ t => p.ok t) outer sub
    (.var (v := v) (i := 1) (w.assumeFace (φ := right) rfl) j)
    (.absurd (sub.sound.1.assumeFace (φ := right) rfl)
      ((w.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl) empty) ent

#print axioms deep

private theorem duplicateImage {G : Tel μ} {Z : RealizedTable μ μ G.1}
    {q : Horizontal.Points (Γ.retype Δ) (push G Z).1}
    (hit : (Shapes.atlas μ).points (Γ.retype Δ) (push G Z) = some q) :
    LocalBranches.Images G (push G Z) q nest Z.display.proj := by
  have both : TopeEntails (Γ.retype Δ).cubes (Γ.retype Δ).topes (.disj .top .top) :=
    .disjIntroL .topIntro
  obtain ⟨d, inner⟩ := Shapes.split (G := push G Z) hit both (𝟙 (push G Z).1)
  intro i b e
  have good := LocalBranches.Images.rename (q := q) (Renames.drop G Z) e
  unfold nest
  split
  · subst i
    exact LocalBranches.repeat_read (LocalBranches.found inner) good
  · exact good

private def atZero : CubeSubst [] Γ.cubes := CubeSubst.single (Ξ := []) .zero

open RzkBridge.IntervalCoercion

private def originalBinder : Prop :=
    let J := Binder.model (L := L) K hμ hints
    (Derivable L (.hasType Γz cz Az) ∧ J.Valid (.hasType Γz cz Az)) ∧
    (Derivable L (.convTerm (Γz.withFace face) cz bz Az) ∧
      J.Valid (.convTerm (Γz.withFace face) cz bz Az)) ∧
    J.Valid (.hasType Γz z Tz) ∧ J.Valid (.subType Γz Tz Az (.lam Tz (.var 0)))

private theorem oldMiss :
    ¬ (Nested.model (L := L) K hμ hints).Valid (.hasType Γz cz Az) := by
  rintro ⟨G, h, _⟩
  have miss : (Nested.model (L := L) K hμ hints).interpCtx Γz = none := by
    change (telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types).bind
      (fun G => (evaluate (L := L) K hμ Γ.types G T).map (push G)) = none
    cases telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types <;> rfl
  have e := h.1
  rw [miss] at e
  cases e

#print axioms oldMiss

private theorem moved :
    let J := Nested.model (L := L) K hμ hints
    let R := Expr.restrict V face nested
    let j := Judgment.isType (Γ.withTerm A) R .zero
    let k := Judgment.subType (Γ.withTerm A) R V (.lam R (.var 0))
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) ∧
    (∃ (G : Tel μ) (Z : RealizedTable μ μ G.1) (o : Restricted.Output G),
      Nested.resolve (L := L) K hμ hints Γ G A face b = some o ∧
      Nested.resolve (L := L) K hμ hints (Γ.withTerm A) (push G Z) V face nested =
        some (o.reindex (F := push G Z) Z.display.proj)) ∧
    let γ := (Γ.withTerm A).substCube atZero
    let Y := Expr.restrict V (face.subst atZero) (nested.substCube atZero)
    let j₀ := Judgment.isType γ Y .zero
    let k₀ := Judgment.subType γ Y V (.lam Y (.var 0))
    (Derivable L j₀ ∧ J.Valid j₀) ∧ (Derivable L k₀ ∧ J.Valid k₀) ∧ originalBinder K hμ := by
  obtain ⟨G, e, _, s, vars⟩ := (tel K).compute (hμ := hμ) (Shapes.base Γ.cubes Γ.topes)
  obtain ⟨_, Z, a, _⟩ := (formA K).compute (hμ := hμ) s
  have f : Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Δ = some (push G Z) := by
    change (Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types).bind
      (fun B => (evaluate (L := L) K hμ Γ.types B A).map (push B)) = _
    rw [e, Option.bind_some, a, Option.map_some]
  obtain ⟨c, hit, _⟩ := Shapes.placed (γ := Γ) (φ := face) (tel K) e
  obtain ⟨p, pts, _⟩ := c.target
  obtain ⟨_, ⟨B, u⟩, _, l, i⟩ := vars (i := 1) (A := .var 0) rfl
  obtain ⟨_, ⟨C, v⟩, _, r, j⟩ := vars (i := 0) (A := .var 1) rfl
  have m : B = Z := Option.some.inj (l.symm.trans a)
  have m' : C = Z := Option.some.inj (r.symm.trans a)
  subst B C
  have ent : TopeEntails Γ.cubes (Γ.withFace face).topes (.disj left right) := .assume (.head _)
  obtain ⟨d, cut⟩ := Shapes.split (G := c.F) pts ent (𝟙 c.F.1)
  have xl := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have w := second.assumeFace (φ := face) rfl
  have empty : TopeEntails Γ.cubes [right, left, face] .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  have src : LocalBranches.Rule c.F (Z.reindex c.i) p L A (𝟙 c.F.1) (Γ.withFace face) b :=
    .ofConversion (form.assumeFace (φ := face) rfl) rfl (fun _ _ t => p.ok t) cut
      (.var (v := (ordinalComprehension μ).reindex c.i u) (i := 1) xl (c.slots i))
      (.var (v := (ordinalComprehension μ).reindex c.i v) (i := 0)
        (w.assumeFace (φ := right) rfl) (c.slots j))
      (.absurd (xl.assumeFace (φ := right) rfl)
        ((w.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl) empty) ent
  have codes : CodeImages L Γ.types Δ nest := by
    intro i l h
    match i with
    | 0 | 1 => cases h
    | 2 =>
      cases h
      exact (PrincipalLevel.var (i := 3) (l := .zero) rfl).universeType zero
    | n + 3 => cases h
  have q := Shapes.selected (γ := Γ.retype Δ) (G := push G Z) (Shapes.root f).1
  have h := Nested.action (G := G) (F := push G Z) (Δ := Δ) (τ := Z.display.proj) hints (tel K) (.extend (tel K) (formA K))
    e f (formA K) a hit pts src typedNest codes
    ((LocalBranches.assign_iff (G := G) (F := push G Z) (τ := Z.display.proj)).mpr
      ⟨by change _ = (Z.display.proj ≫ LocalBranches.projection G.2) ≫ 𝟙 _
          exact (Category.comp_id _).symm, duplicateImage q⟩)
  have u := Nested.mixed (G := G) (F₀ := push G Z) (Δ := Δ) (τ₀ := Z.display.proj)
    atZero hints (tel K) (.extend (tel K) (formA K))
    e f (formA K) a hit pts src typedNest codes rfl rfl
    ((LocalBranches.assign_iff (G := G) (F := push G Z) (τ := Z.display.proj)).mpr
      ⟨by change _ = (Z.display.proj ≫ LocalBranches.projection G.2) ≫ 𝟙 _
          exact (Category.comp_id _).symm, duplicateImage q⟩)
  have n := Binder.sound hints (tel K) e (formA K) a hit pts src rfl
  exact ⟨h.1.2.2, h.2.1.2.2, ⟨G, Z, h.2.2⟩, u.1.2.2, u.2.1.2.2,
    ⟨czd, n.2.2.1.2⟩, ⟨czbd, n.2.2.2.1.2⟩, n.1, n.2.1⟩

#print axioms moved
end
