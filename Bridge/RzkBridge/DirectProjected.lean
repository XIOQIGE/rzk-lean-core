import RzkBridge.DirectGluing
import RzkCore.DependentSigma

/-!
# Decode an ordinary first projection in a type position

The raw type of the second projection from a pointed pair is the first
projection. It must be interpreted before reducing the projection.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Projected

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} (H : OrdinalHierarchy μ L.height)
    (hμ : μ.IsInaccessible) (hints : Hints) {Γ Δ : TyCtx} {A B p a b : Expr}
    {G F : Tel μ} {ctx : Context} {l k : Level}

/-- The projection hint identifies a literal universe. Check the
computed entry against that classifier before decoding its section. -/
def project (Γ : TyCtx) (G : Tel μ) (p : Expr) : Option (RealizedTable μ μ G.1) := by
  classical
  exact match hints Γ (.fst p) with
  | some (.univ l, _) =>
    if h : L.Allows l then
      let i := index L l h
      (run H hμ hints Γ G (.fst p)).bind fun z =>
        (check ((H.family i).U G.1) z).map (H.decode i)
    else none
  | _ => none

def read (Γ : TyCtx) (G : Tel μ) (A : Expr) : Option (RealizedTable μ μ G.1) :=
  match evaluate H hμ Γ G A with
  | some X => some X
  | none => match A with
    | .fst p => project H hμ hints Γ G p
    | _ => none

def model (atlas : Horizontal.Atlas μ) (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) :
    PartialInterpretation (ordinary μ) L :=
  { Horizontal.model H hμ hints atlas base with
    interpType ctx G := read H hμ hints ctx.types G }

variable {H hμ hints} {atlas : Horizontal.Atlas μ}
    {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

theorem keep {X : RealizedTable μ μ G.1} (e : evaluate H hμ Γ G A = some X) :
    read H hμ hints Γ G A = some X := by
  unfold read
  rw [e]

theorem decode (hl : L.Allows l) (key : hints Γ (.fst p) = some (.univ l, B))
    {v : H.Code G.1 (index L l hl)}
    (e : run H hμ hints Γ G (.fst p) = some ⟨_, v⟩) :
    read H hμ hints Γ G (.fst p) = some (H.decode _ v) := by
  change project H hμ hints Γ G p = _
  simp only [project, key, dite_eq_left hl, e, Option.bind_some]
  erw [check_ok v, Option.map_some]

theorem lifted {j : Judgment} (h : (Horizontal.model H hμ hints atlas base).Valid j) :
    (model H hμ hints atlas base).Valid j := by
  cases j with
  | isContext => exact h
  | isType =>
    obtain ⟨G, ok, X, e, s⟩ := h
    exact ⟨G, ok, X, keep e, s⟩
  | hasType | termEq | convTerm =>
    obtain ⟨G, ok, X, e, r⟩ := h
    exact ⟨G, ok, X, keep e, r⟩
  | convType =>
    obtain ⟨G, ok, X, e, f⟩ := h
    exact ⟨G, ok, X, keep e, keep f⟩
  | typeEq =>
    obtain ⟨G, ok, X, e, f, s⟩ := h
    exact ⟨G, ok, X, keep e, keep f, s⟩
  | subType =>
    obtain ⟨G, ok, X, Y, e, f, r⟩ := h
    exact ⟨G, ok, X, Y, keep e, keep f, r⟩

/-- Pulling the decoded generic code back along a section gives the
decoded section. The universe chart may change under pullback. -/
theorem generic_decode (hl : L.Allows l) (s : Slots L H Γ G)
    (v : H.Code G.1 (index L l hl))
    {Y : RealizedTable μ μ ((H.family (index L l hl)).U G.1).display.total}
    (y : evaluate H hμ ((.id, .univ l) :: Γ)
      (push G ((H.family (index L l hl)).U G.1)) (.var 0) = some Y) :
    Y.reindex v.val = H.decode _ v := by
  let X := (H.family (index L l hl)).U G.1
  have x : evaluate H hμ Γ G (.univ l) = some X := eval_univ hl
  have ext : Slots L H _ _ := extend_slots s x
  have eq : ((.id, Expr.univ l) :: Γ)[0]? = some (.id, .univ l) := rfl
  obtain ⟨w⟩ := ext eq
  have ey : Y = H.decode _ w.code := Option.some.inj (y.symm.trans (w.eval eq))
  have hit : top X = (⟨_, w.code⟩ : Entry μ X.display.total) := Option.some.inj w.lookup
  have next := top_section (T := X) v
  erw [hit, pull_code (H := H)] at next
  have hv : H.subst v.val w.code = v := eq_of_heq (Sigma.mk.inj_iff.mp next).2
  rw [ey, ← H.decode_subst, hv]

theorem denotes {X : RealizedTable μ μ G.1} {v : Section (ordinalSplit μ) X}
    (c : Computes H hμ hints ctx.types G a A ⟨X, v⟩) :
    (model H hμ hints atlas base).TermDenotes ctx G X a v := by
  have t := c.denotes (base := base)
  cases a <;> try exact t
  case recOr =>
    have e := c.term
    cases e

private theorem family (H : OrdinalHierarchy μ L.height) (Γ : TyCtx)
    (hl : L.Allows l) : Form H ((.id, .univ l) :: Γ) (.var 0) l :=
  .basic ((PrincipalLevel.var rfl).universeType hl)

theorem snd (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (hl : L.Allows l)
    (d : Typing H hints ctx.cubes ctx.types p (.sigma (.univ l) (.var 0)))
    (left : hints ctx.types (.fst p) = some (.univ l, .var 0))
    (right : hints ctx.types (.snd p) = some (.univ l, .var 0)) :
    let j := Judgment.hasType ctx (.snd p) (.fst p)
    Derivable L j ∧ (model H hμ hints atlas base).Valid j := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  let X := (H.family (index L l hl)).U G.1
  have x : evaluate H hμ ctx.types G (.univ l) = some X := eval_univ hl
  have ext : Slots L H _ _ := extend_slots s x
  obtain ⟨_, Y, y, _⟩ := (family H ctx.types hl).compute (hμ := hμ) ext
  obtain ⟨_, cp⟩ := d.compute s vars
  obtain ⟨v, e⟩ := cp.atType (sigma_eval x y)
  have f := run_fst (binding left x y) e
  have g := run_snd (binding right x y) e
  have z := decode hl left f
  erw [← generic_decode hl s _ y] at z
  let t := (ordinalDependentSums hμ.isRegular).snd v
  refine ⟨.sigmaSnd (d.erase ok.2.1 rfl rfl), G, ok, _, z, t, ?_⟩
  change (Terms.model H hμ hints base).interpOtherTerm ctx G _ (.snd p) = some t
  simp only [Terms.model, g]
  exact check_ok _

private theorem ordinary_image {Ξ : CubeCtx} {X : RealizedTable μ μ G.1}
    (d : Typing H hints Ξ Γ a A) (t : evaluate H hμ Γ G a = some X) :
    Admissible Γ A a := by
  intro j e
  cases d with
  | @var _ B i hit =>
    refine ⟨i, rfl, ?_⟩
    cases B <;> simp only [annotation, Expr.renameTerm] at e <;> cases e
    exact hit
  | lam | pair => cases e
  | app | fst | snd => cases t

/-- Dependent second β uses the original projected type on both sides.
The first argument can be any code variable of the given universe. -/
theorem sndBeta (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (hl : L.Allows l) (u : Form H ctx.types (.univ l) k)
    (da : Typing H hints ctx.cubes ctx.types a (.univ l))
    (db : Typing H hints ctx.cubes ctx.types b a)
    (sa : a.checkScope ctx.cubes ctx.types.length = true)
    (sb : b.checkScope ctx.cubes ctx.types.length = true)
    (both : hints ctx.types (.pair a b) = some (.univ l, .var 0))
    (left : hints ctx.types (.fst (.pair a b)) = some (.univ l, .var 0))
    (right : hints ctx.types (.snd (.pair a b)) = some (.univ l, .var 0)) :
    let j := Judgment.termEq ctx (.snd (.pair a b)) b (.fst (.pair a b))
    Derivable L j ∧ (model H hμ hints atlas base).Valid j := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  have w := family H ctx.types hl
  have aTy := u.erase ok.2.1 rfl
  have c : CheckedContext L (ctx.withTerm (.univ l)) :=
    .extendContext ok.2.1 aTy (u.scope _)
  have bTy := w.erase c rfl
  have ta := da.erase ok.2.1 rfl rfl
  have tb := db.erase ok.2.1 rfl rfl
  have pair := Derivable.sigmaPair aTy bTy ta tb
  refine ⟨.termEqStep (.sigmaSnd pair)
    (.sigmaSndBetaRhs aTy bTy ta tb rfl sa sb)
    (.sigmaPairSndBeta aTy bTy ta tb rfl sa sb), ?_⟩
  let X := (H.family (index L l hl)).U G.1
  have x : evaluate H hμ ctx.types G (.univ l) = some X := eval_univ hl
  have ext : Slots L H _ _ := extend_slots s x
  obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) ext
  obtain ⟨_, ca⟩ := da.compute s vars
  obtain ⟨v, ea⟩ := ca.atType x
  obtain ⟨_, cb⟩ := db.compute s vars
  have m := instantiate s x v (ordinary_image da cb.type)
    (by intro i eq; rw [eq] at ea; exact ea)
  have ty : evaluate H hμ ctx.types G a = some (Y.reindex v.val) :=
    w.natural (Ξ := ctx.cubes) m y
  obtain ⟨z, eb⟩ := cb.atType ty
  have ep := run_pair (binding both x y) ea eb
  have e₁ := run_fst (binding left x y) ep
  have e₂ := run_snd (binding right x y) ep
  have law := (ordinalDependentSums hμ.isRegular).components_pair (B := Y) ⟨v, z⟩
  unfold DependentSums.fst at e₁
  unfold DependentSums.snd DependentSums.fst at e₂
  erw [law] at e₁ e₂
  have t := decode hl left e₁
  erw [← generic_decode hl s v y] at t
  have value : Computes H hμ hints ctx.types G b a ⟨_, z⟩ := ⟨ty, eb⟩
  refine ⟨G, ok, _, t, z, ?_, denotes value⟩
  change (Terms.model H hμ hints base).interpOtherTerm ctx G _ (.snd (.pair a b)) = some z
  simp only [Terms.model, e₂]
  exact check_ok _

private abbrev P := ordinalComprehension μ

/-- Both the unreduced projected type and the packed second entry
commute with the same substitution. -/
theorem action {Ξ : CubeCtx} {keys : Hints} {σ : F.1 ⟶ G.1} {t : TermSubst}
    (hl : L.Allows l) (u : Form H Γ (.univ l) k)
    (d : Typing H hints Ξ Γ p (.sigma (.univ l) (.var 0)))
    (left : hints Γ (.fst p) = some (.univ l, .var 0))
    (right : hints Γ (.snd p) = some (.univ l, .var 0))
    (vars : Declarations H hμ Γ G) (m : Moves H Γ Δ G F t σ)
    (images : Images H hμ keys G F Δ t σ)
    (fst : Aligned hints keys Ξ Γ Δ t (.fst p))
    (snd : Aligned hints keys Ξ Γ Δ t (.snd p)) :
    ∃ z : Entry μ G.1,
      read H hμ hints Γ G (.fst p) = some z.1 ∧
      run H hμ hints Γ G (.snd p) = some z ∧
      read H hμ keys Δ F ((Expr.fst p).substTerm Ξ t) = some (pull σ z).1 ∧
      run H hμ keys Δ F ((Expr.snd p).substTerm Ξ t) = some (pull σ z) := by
  let X := (H.family (index L l hl)).U G.1
  have x : evaluate H hμ Γ G (.univ l) = some X := eval_univ hl
  have ext : Slots L H _ _ := extend_slots m.src x
  have w := family H Γ hl
  obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) ext
  obtain ⟨_, cp⟩ := d.compute m.src vars
  obtain ⟨v, e⟩ := cp.atType (sigma_eval x y)
  have ef := run_fst (binding left x y) e
  have es := run_snd (binding right x y) e
  have a := decode hl left ef
  let D := ordinalDependentSums hμ.isRegular
  have law := generic_decode hl m.src (D.fst v) y
  erw [← law] at a
  refine ⟨⟨_, D.snd v⟩, a, es, ?_, ?_⟩
  · have first := (Typing.fst u w d left).action vars m images fst ef
    rw [Expr.substTerm] at first ⊢
    erw [pull_code (H := H)] at first
    have key : keys Δ (.fst (p.substTerm Ξ t)) = some (.univ l, .var 0) := fst.1 left
    have q := decode hl key first
    rw [H.decode_subst, ← law] at q
    exact q
  · have wx := u.natural (Ξ := Ξ) m x
    have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
    have key := binding (snd.1 right) wx wy
    rw [Expr.substTerm] at key ⊢
    have pe : pull σ (μ := μ) ⟨_, v⟩ =
        ⟨D.form (X.reindex σ) (Y.reindex (P.square σ X).map),
          (P.reindex σ v).transport (D.form_reindex σ X Y)⟩ := pack _ rfl
    have pv := (d.action vars m images snd.2 e).trans (congrArg some pe)
    exact (run_snd key pv).trans (congrArg some
      (pull_snd (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v).symm)

/-- At every generalized test, compute the lifted telescope and
the actual type and second projection over both bases. -/
theorem tests {C D : BisimplicialSet.{u}} {Ξ : CubeCtx}
    (tel : Telescope H Γ) (hl : L.Allows l) (u : Form H Γ (.univ l) k)
    (d : Typing H hints Ξ Γ p (.sigma (.univ l) (.var 0)))
    (left : hints Γ (.fst p) = some (.univ l, .var 0))
    (right : hints Γ (.snd p) = some (.univ l, .var 0))
    (g : D ⟶ C) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (q : G.1 ⟶ C) (r : F.1 ⟶ D),
      telescope H hμ C Γ = some G ∧ telescope H hμ D Γ = some F ∧
      Projects C G q ∧ Projects D F r ∧ σ ≫ q = r ≫ g ∧
      ∃ z : Entry μ G.1,
        read H hμ hints Γ G (.fst p) = some z.1 ∧
        run H hμ hints Γ G (.snd p) = some z ∧
        read H hμ hints Γ F (.fst p) = some (pull σ z).1 ∧
        run H hμ hints Γ F (.snd p) = some (pull σ z) := by
  obtain ⟨G, F, σ, q, r, e, f, a, b, eq, ren, m⟩ := tel.change (hμ := hμ) g
  obtain ⟨G', t, _, _, vars⟩ := tel.compute (hμ := hμ) C
  have id := Option.some.inj (t.symm.trans e)
  subst G'
  have w := action hl u d left right vars m (Images.renaming ren)
    (Aligned.refl hints _ _ _) (Aligned.refl hints _ _ _)
  simp only [Expr.substTerm_id] at w
  exact ⟨G, F, σ, q, r, e, f, a, b, eq, w⟩

/-- A first projection at a literal universe serves as both a term
and its decoded type in the same model, with the same chosen code. -/
theorem formation (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (hl : L.Allows l)
    (d : Typing H hints ctx.cubes ctx.types (.fst p) (.univ l))
    (key : hints ctx.types (.fst p) = some (.univ l, B)) :
    let J := model H hμ hints atlas base
    let a := Judgment.hasType ctx (.fst p) (.univ l)
    let b := Judgment.isType ctx (.fst p) l
    (Derivable L a ∧ J.Valid a) ∧ (Derivable L b ∧ J.Valid b) ∧
    ∃ (G : Tel μ) (v : H.Code G.1 (index L l hl)),
      J.interpCtx ctx = some G ∧ J.TermDenotes ctx G _ (.fst p) v ∧
      J.interpType ctx G (.fst p) = some (H.decode _ v) := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  let X := (H.family (index L l hl)).U G.1
  have x : evaluate H hμ ctx.types G (.univ l) = some X := eval_univ hl
  obtain ⟨_, c⟩ := d.compute s vars
  obtain ⟨v, r⟩ := c.atType x
  have t := decode hl key r
  have raw := d.erase ok.2.1 rfl rfl
  have den := denotes (base := base) (atlas := atlas) (ctx := ctx)
    (H := H) (hμ := hμ) (a := .fst p) (A := .univ l) (X := X) (v := v)
    (hints := hints) ⟨x, r⟩
  exact ⟨⟨raw, G, ok, X, keep (hints := hints) x, v, den⟩,
    ⟨.typeOfMember raw hl, G, ok, _, t, hl.1, index L _ hl, rfl, ordinalDecode_small (H.le _) _⟩,
    G, v, ok.1, den, t⟩

end
end RzkBridge.Direct.Projected
