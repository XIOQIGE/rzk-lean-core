import RzkBridge.BoundaryCoverBaseChange

/-!
# Ordered typed patches on a fixed bisimplicial domain

This implements the prescribed-value part of Phase III C1, specification
`8c97f8ab716bc372`, split-guards §§3,6 at revision
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`. The inputs are a union
with its cellwise cover, its ordered mono pieces and actual overlap
equalities in one value display. The output is an unmarked restriction.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge

universe u

variable {U X E T D : BisimplicialSet.{u}} {j : U ⟶ X} {q : E ⟶ X} {k : ℕ}

/-- The ordered pieces of a supplied union, jointly surjective on all cells. -/
structure OrderedPatchCover (U : BisimplicialSet.{u}) (k : ℕ) where
  Piece : Fin k → BisimplicialSet.{u}
  inc : (i : Fin k) → Piece i ⟶ U
  mono (i : Fin k) : Mono (inc i)
  covers : ∀ ⦃m n : Degree⦄ (x : (U.obj m).obj n), ∃ i, Nonempty (Fiber (inc i) x)

namespace OrderedPatchCover

variable (P : OrderedPatchCover U k)

/-- Each position has its own typed prescription. -/
abbrev Values (j : U ⟶ X) (q : E ⟶ X) :=
  (i : Fin k) → TypedBoundary (P.inc i ≫ j) q

/-- Prescriptions agree on the actual pullback of each pair of pieces. -/
def Matches (a : P.Values j q) : Prop :=
  ∀ i h, pullback.fst (P.inc i) (P.inc h) ≫ (a i).val =
    pullback.snd (P.inc i) (P.inc h) ≫ (a h).val

theorem Matches.on_overlap {P : OrderedPatchCover U k} {a : P.Values j q}
    (ha : P.Matches a) {i h : Fin k} (x : D ⟶ P.Piece i) (y : D ⟶ P.Piece h)
    (w : x ≫ P.inc i = y ≫ P.inc h) : x ≫ (a i).val = y ≫ (a h).val := by
  calc
    x ≫ (a i).val = pullback.lift x y w ≫ pullback.fst _ _ ≫ (a i).val := by simp
    _ = pullback.lift x y w ≫ pullback.snd _ _ ≫ (a h).val := by rw [ha i h]
    _ = y ≫ (a h).val := by simp

private theorem matches_cell {a : P.Values j q} (ha : P.Matches a) {i h : Fin k}
    {m n : Degree} (x : ((P.Piece i).obj m).obj n) (y : ((P.Piece h).obj m).obj n)
    (w : ((P.inc i).app m).app n x = ((P.inc h).app m).app n y) :
    ((a i).val.app m).app n x = ((a h).val.app m).app n y := by
  have eq := ha.on_overlap (bisimplexMap x) (bisimplexMap y) (by
    rw [← bisimplexMap_natural, ← bisimplexMap_natural, w])
  rw [← bisimplexMap_natural, ← bisimplexMap_natural] at eq
  exact (bisimplexEquiv _ _ E).symm.injective eq

theorem hom_ext {F : BisimplicialSet.{u}} {b c : U ⟶ F}
    (h : ∀ i, P.inc i ≫ b = P.inc i ≫ c) : b = c := by
  ext m n x
  obtain ⟨i, ⟨y, hy⟩⟩ := P.covers x
  rw [← hy]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h i) m) n) y

variable (a : P.Values j q) (ha : P.Matches a)

private noncomputable def cellVal {m n : Degree} (x : (U.obj m).obj n) :
    (E.obj m).obj n :=
  let i := (P.covers x).choose
  let y := Classical.choice (P.covers x).choose_spec
  ((a i).val.app m).app n y.val

include ha

private theorem cellVal_eq {m n : Degree} {x : (U.obj m).obj n} (i : Fin k)
    (y : Fiber (P.inc i) x) : P.cellVal a x = ((a i).val.app m).app n y.val := by
  let z := Classical.choice (P.covers x).choose_spec
  exact P.matches_cell ha z.val y.val (z.property.trans y.property.symm)

private noncomputable def glueMap : U ⟶ E where
  app m :=
    { app n := ↾P.cellVal a
      naturality := by
        intro n n' β
        ext x
        obtain ⟨i, ⟨y, hy⟩⟩ := P.covers x
        let yn := ((P.Piece i).obj m).map β y
        have wn : ((P.inc i).app m).app n' yn = (U.obj m).map β x := by
          have h := types_congr_hom (((P.inc i).app m).naturality β) y
          change ((P.inc i).app m).app n' yn =
            (U.obj m).map β (((P.inc i).app m).app n y) at h
          rwa [hy] at h
        change P.cellVal a ((U.obj m).map β x) = (E.obj m).map β (P.cellVal a x)
        rw [P.cellVal_eq a ha i ⟨yn, wn⟩, P.cellVal_eq a ha i ⟨y, hy⟩]
        exact types_congr_hom (((a i).val.app m).naturality β) y }
  naturality := by
    intro m m' α
    ext n x
    obtain ⟨i, ⟨y, hy⟩⟩ := P.covers x
    let ym := ((P.Piece i).map α).app n y
    have wm : ((P.inc i).app m').app n ym = (U.map α).app n x := by
      have h := types_congr_hom (NatTrans.congr_app ((P.inc i).naturality α) n) y
      change ((P.inc i).app m').app n ym =
        (U.map α).app n (((P.inc i).app m).app n y) at h
      rwa [hy] at h
    change P.cellVal a ((U.map α).app n x) = (E.map α).app n (P.cellVal a x)
    rw [P.cellVal_eq a ha i ⟨ym, wm⟩, P.cellVal_eq a ha i ⟨y, hy⟩]
    exact types_congr_hom (NatTrans.congr_app ((a i).val.naturality α) n) y

private theorem glueMap_inc (i : Fin k) : P.inc i ≫ P.glueMap a ha = (a i).val := by
  ext m n x
  exact P.cellVal_eq a ha i ⟨x, rfl⟩

/-- Glue to one typed prescription on the union. -/
noncomputable def glue : TypedBoundary j q where
  val := P.glueMap a ha
  over := P.hom_ext fun i => by
    rw [← Category.assoc, P.glueMap_inc a ha i, (a i).over]

theorem glue_inc (i : Fin k) : P.inc i ≫ (P.glue a ha).val = (a i).val :=
  P.glueMap_inc a ha i

theorem glue_unique (b : TypedBoundary j q) (hb : ∀ i, P.inc i ≫ b.val = (a i).val) :
    b = P.glue a ha := by
  have eq := P.hom_ext (fun i => (hb i).trans (P.glue_inc a ha i).symm)
  cases b
  cases eq
  rfl

/-- Testing the glued prescription amounts to testing every ordered position
against the same ambient section. -/
theorem glue_agrees_iff {σ : T ⟶ X} (z : Over q σ) :
    (P.glue a ha).Agrees z ↔ ∀ i, (a i).Agrees z := by
  constructor
  · intro h i F s x eq
    rw [← P.glue_inc a ha i, ← Category.assoc]
    exact h s (x ≫ P.inc i) (by rwa [Category.assoc])
  · intro h F s x eq
    ext m n f
    obtain ⟨i, ⟨y, hy⟩⟩ := P.covers ((x.app m).app n f)
    let t := (s.app m).app n f
    have w : bisimplexMap t ≫ σ = bisimplexMap y ≫ P.inc i ≫ j := by
      rw [← Category.assoc, ← bisimplexMap_natural (P.inc i), hy]
      dsimp only [t]
      rw [bisimplexMap_natural s, bisimplexMap_natural x, Category.assoc, Category.assoc, eq]
    have e := h i (bisimplexMap t) (bisimplexMap y) w
    rw [← P.glue_inc a ha i, ← Category.assoc, ← bisimplexMap_natural (P.inc i), hy,
      ← bisimplexMap_natural z.val, ← bisimplexMap_natural (P.glue a ha).val] at e
    exact (bisimplexEquiv _ _ E).symm.injective e

variable [Mono j]

/-- A solution retains the actual ambient leaf for explicit forgetting. -/
noncomputable def sections (σ : T ⟶ X) :
    Over (P.glue a ha).proj σ ≃ {z : Over q σ // ∀ i, (a i).Agrees z} :=
  ((P.glue a ha).sections σ).trans (Equiv.subtypeEquivRight (P.glue_agrees_iff a ha))

theorem sections_val {σ : T ⟶ X} (z : Over (P.glue a ha).proj σ) :
    (P.sections a ha σ z).val.val = z.val ≫ (P.glue a ha).forget := rfl

/-- Evaluate an arbitrary constrained solution along a tuple over the domain. -/
noncomputable def eval {σ : T ⟶ X} (z : Over (P.glue a ha).proj σ) (r : D ⟶ T) :
    Over q (r ≫ σ) :=
  precompose (P.sections a ha σ z).val r

theorem eval_forced {σ : T ⟶ X} (z : Over (P.glue a ha).proj σ) (r : D ⟶ T)
    (i : Fin k) (x : D ⟶ P.Piece i) (w : r ≫ σ = x ≫ P.inc i ≫ j) :
    (P.eval a ha z r).val = x ≫ (a i).val :=
  (P.sections a ha σ z).property i r x w

/-- Abstraction of a compatible leaf evaluates to that same leaf at the tuple. -/
theorem eval_abstract {σ : T ⟶ X} (z : Over q σ) (hz : ∀ i, (a i).Agrees z)
    (r : D ⟶ T) :
    P.eval a ha ((P.sections a ha σ).symm ⟨z, hz⟩) r = precompose z r := by
  unfold eval
  rw [Equiv.apply_symm_apply]

/-- Two selected witnesses for the same tuple read the same prescription,
whether or not an ambient solution has been specified. -/
theorem forced_choices {i h : Fin k} (x : D ⟶ P.Piece i) (y : D ⟶ P.Piece h)
    (w : x ≫ P.inc i ≫ j = y ≫ P.inc h ≫ j) :
    x ≫ (a i).val = y ≫ (a h).val :=
  ha.on_overlap x y ((cancel_mono j).mp (by simpa only [Category.assoc] using w))

omit [Mono j] ha in
/-- The pieces' vertical reflection suffices for the union to reflect. -/
theorem reflects (h : ∀ i, ReflectsVertical (P.inc i ≫ j)) : ReflectsVertical j := by
  intro m n n' β y
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨i, ⟨w, hw⟩⟩ := P.covers x
  obtain ⟨⟨v, hv⟩⟩ := h i β y ⟨⟨w, (congrArg ((j.app m).app n') hw).trans hx⟩⟩
  exact ⟨⟨((P.inc i).app m).app n v, hv⟩⟩

/-- Conditional relative Reedy formation on the fixed domain. -/
theorem reedy (h : ∀ i, ReflectsVertical (P.inc i ≫ j)) (hq : IsReedyFibration q) :
    IsReedyFibration (P.glue a ha).proj :=
  (P.glue a ha).reedy (P.reflects h) hq

omit ha

section Pullback

variable {U' X' E' : BisimplicialSet.{u}} {p : U' ⟶ U} {σ : X' ⟶ X}
  {j' : U' ⟶ X'} {q' : E' ⟶ X'} {e : E' ⟶ E}

/-- Pull the pieces to the new union without changing their positions. -/
noncomputable def pull (p : U' ⟶ U) : OrderedPatchCover U' k where
  Piece i := pullback (P.inc i) p
  inc i := pullback.snd (P.inc i) p
  mono i := by
    let := P.mono i
    infer_instance
  covers := by
    intro m n x
    obtain ⟨i, hi⟩ := P.covers ((p.app _).app _ x)
    exact ⟨i, hi.map (fiberEquiv (IsPullback.of_hasPullback (P.inc i) p) x).symm⟩

/-- The projection back to the original piece at the same position. -/
noncomputable abbrev pieceMap (p : U' ⟶ U) (i : Fin k) :
    (P.pull p).Piece i ⟶ P.Piece i :=
  pullback.fst (P.inc i) p

theorem pieceSquare (p : U' ⟶ U) (i : Fin k) :
    IsPullback (P.pieceMap p i) ((P.pull p).inc i) (P.inc i) p :=
  IsPullback.of_hasPullback (P.inc i) p

variable (face : IsPullback p j' j σ) (ambient : IsPullback e q' q σ)

/-- Reindex all the typed prescriptions in the pulled display. -/
noncomputable def pullValues : (P.pull p).Values j' q' := fun i =>
  (a i).pull ((P.pieceSquare p i).paste_vert face) ambient

include ha
omit [Mono j] in
/-- Every new overlap maps into the old overlap of the same two positions. -/
theorem pull_matches : (P.pull p).Matches (P.pullValues a face ambient) := by
  intro i h
  let l := (P.pull p).inc i
  let r := (P.pull p).inc h
  let f := pullback.fst l r
  let g := pullback.snd l r
  have w : (f ≫ P.pieceMap p i) ≫ P.inc i = (g ≫ P.pieceMap p h) ≫ P.inc h := by
    simp only [Category.assoc, (P.pieceSquare p i).w, (P.pieceSquare p h).w]
    rw [← Category.assoc f, pullback.condition, Category.assoc]
  apply ambient.hom_ext
  · change (f ≫ (P.pullValues a face ambient i).val) ≫ e =
      (g ≫ (P.pullValues a face ambient h).val) ≫ e
    simp only [Category.assoc, pullValues, TypedBoundary.pull_val]
    exact (Category.assoc _ _ _).symm.trans
      ((ha.on_overlap _ _ w).trans (Category.assoc _ _ _))
  · simp only [Category.assoc, TypedBoundary.over]
    rw [← Category.assoc (pullback.fst l r), pullback.condition, Category.assoc]

omit [Mono j] in
/-- Pulling the glued value gives the glue of the pulled ordered prescriptions. -/
theorem pull_glue :
    (P.glue a ha).pull face ambient =
      (P.pull p).glue (P.pullValues a face ambient) (P.pull_matches a ha face ambient) := by
  apply (P.pull p).glue_unique
  intro i
  apply ambient.hom_ext
  · simp only [Category.assoc, pullValues, TypedBoundary.pull_val]
    rw [← Category.assoc ((P.pull p).inc i), ← (P.pieceSquare p i).w,
      Category.assoc, P.glue_inc]
  · simp only [Category.assoc, TypedBoundary.over]

/-- The re-glued boundary is the cartesian restriction of the original
one, and its comparison commutes with explicit forgetting. -/
theorem pull_restriction :
    let b := (P.pull p).glue (P.pullValues a face ambient) (P.pull_matches a ha face ambient)
    ∃ d : b.total ⟶ (P.glue a ha).total,
      IsPullback d b.proj (P.glue a ha).proj σ ∧
        d ≫ (P.glue a ha).forget = b.forget ≫ e := by
  dsimp only
  rw [← P.pull_glue a ha face ambient]
  exact ⟨_, (P.glue a ha).pull_cartesian face ambient,
    (P.glue a ha).pullMap_forget face ambient⟩

/-- Evaluating a pulled solution and projecting its value gives evaluation of
the transported solution at the very same tuple. -/
theorem eval_pull [Mono j'] {τ : T ⟶ X'} (r : D ⟶ T) :
    let b := (P.pull p).glue (P.pullValues a face ambient) (P.pull_matches a ha face ambient)
    ∀ {d : b.total ⟶ (P.glue a ha).total}
      (square : IsPullback d b.proj (P.glue a ha).proj σ)
      (_forget : d ≫ (P.glue a ha).forget = b.forget ≫ e)
      (z : Over b.proj τ),
      ((P.pull p).eval _ _ z r).val ≫ e =
        (P.eval a ha (sectionsOfPullback square τ z) r).val := by
  intro b d square forget z
  change (r ≫ z.val ≫ b.forget) ≫ e =
    r ≫ (z.val ≫ d) ≫ (P.glue a ha).forget
  simp only [Category.assoc, forget]

end Pullback

end OrderedPatchCover
end RzkBridge
