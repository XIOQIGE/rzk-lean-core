import RzkBridge.DirectTerms
import RzkCore.DependentSigma

/-!
# Ordinary computation and comparison by compatible sections

In the annotated fragment, equality derivations include both β and η
for dependent products and sums. The generic argument is the diagonal
over the projection. No closed witness in a fiber is needed.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Terms

open Formation Substitution

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {hμ : μ.IsInaccessible} {Γ Δ : TyCtx} {A B a b f g p : Expr} {l k : Level}
    {G F : Tel μ} {Ξ : CubeCtx} {hints : Hints}
    {ctx : Context} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

theorem sigmaEta (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (u : Form H ctx.types A l) (w : Form H ((.id, A) :: ctx.types) B k)
    (d : Typing H hints ctx.cubes ctx.types p (.sigma A B))
    (left : hints ctx.types (.fst p) = some (A, B))
    (right : hints ctx.types (.snd p) = some (A, B))
    (both : hints ctx.types (.pair (.fst p) (.snd p)) = some (A, B)) :
    let j := Judgment.termEq ctx (.pair (.fst p) (.snd p)) p (.sigma A B)
    Derivable L j ∧ (model H hμ hints base).Valid j := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  have aTy := u.erase ok.2.1 rfl
  have c : CheckedContext L (ctx.withTerm A) := .extendContext ok.2.1 aTy (u.scope _)
  refine ⟨.sigmaEta aTy (w.erase c rfl) (d.erase ok.2.1 rfl rfl), ?_⟩
  obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
  have ext : Slots L H _ _ := extend_slots s x
  obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) ext
  obtain ⟨_, cp⟩ := d.compute s vars
  obtain ⟨v, e⟩ := cp.atType (sigma_eval x y)
  have eq := run_pair (binding both x y) (run_fst (binding left x y) e)
    (run_snd (binding right x y) e)
  have law := (ordinalDependentSums hμ.isRegular).pair_components v
  erw [law] at eq
  exact conversion ok (sigma_eval x y) eq e

private theorem computePair (s : Slots L H ctx.types G)
    (vars : Declarations H hμ ctx.types G)
    (u : Form H ctx.types A l) (w : Form H ((.id, A) :: ctx.types) B k)
    (da : Typing H hints ctx.cubes ctx.types a A)
    (db : Typing H hints ctx.cubes ctx.types b (B.substTerm ctx.cubes (.single a)))
    (adm : Admissible ctx.types A a)
    (both : hints ctx.types (.pair a b) = some (A, B)) :
    ∃ (X : RealizedTable μ μ G.1) (Y : RealizedTable μ μ X.display.total)
      (v : Section (ordinalSplit μ) X) (z : Section (ordinalSplit μ) (Y.reindex v.val)),
      evaluate H hμ ctx.types G A = some X ∧
      evaluate H hμ ((.id, A) :: ctx.types) (push G X) B = some Y ∧
      run H hμ hints ctx.types G a = some ⟨X, v⟩ ∧
      run H hμ hints ctx.types G b = some ⟨_, z⟩ ∧
      run H hμ hints ctx.types G (.pair a b) = some
        ⟨_, (ordinalDependentSums hμ.isRegular).pair (B := Y) ⟨v, z⟩⟩ := by
  obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
  have ext : Slots L H _ _ := extend_slots s x
  obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) ext
  obtain ⟨_, ca⟩ := da.compute s vars
  obtain ⟨v, ea⟩ := ca.atType x
  have m := instantiate s x v adm (by intro i eq; rw [eq] at ea; exact ea)
  obtain ⟨_, cb⟩ := db.compute s vars
  obtain ⟨z, eb⟩ := cb.atType (w.natural m y)
  have ep := run_pair (binding both x y) ea eb
  exact ⟨X, Y, v, z, x, y, ea, eb, ep⟩

theorem sigmaFstBeta (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (u : Form H ctx.types A l) (w : Form H ((.id, A) :: ctx.types) B k)
    (da : Typing H hints ctx.cubes ctx.types a A)
    (db : Typing H hints ctx.cubes ctx.types b (B.substTerm ctx.cubes (.single a)))
    (adm : Admissible ctx.types A a)
    (both : hints ctx.types (.pair a b) = some (A, B))
    (left : hints ctx.types (.fst (.pair a b)) = some (A, B)) :
    let i := Judgment.convTerm ctx (.fst (.pair a b)) a A
    Derivable L i ∧ (model H hμ hints base).Valid i := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  have aTy := u.erase ok.2.1 rfl
  have c : CheckedContext L (ctx.withTerm A) := .extendContext ok.2.1 aTy (u.scope _)
  have bTy := w.erase c rfl
  have ta := da.erase ok.2.1 rfl rfl
  have tb := db.erase ok.2.1 rfl rfl
  obtain ⟨_, Y, v, z, x, y, ea, _, ep⟩ := computePair (ctx := ctx) s vars u w da db adm both
  have e := run_fst (binding left x y) ep
  erw [(ordinalDependentSums hμ.isRegular).fst_beta (B := Y) ⟨v, z⟩] at e
  exact ⟨.sigmaFstBeta (.sigmaPair aTy bTy ta tb) ta, conversion ok x e ea⟩

/-- Compare over the *unreduced* first projection. A projected code
still lies outside the formation grammar at a literal universe binder. -/
theorem sigmaSndBeta (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (u : Form H ctx.types A l) (w : Form H ((.id, A) :: ctx.types) B k)
    (da : Typing H hints ctx.cubes ctx.types a A)
    (db : Typing H hints ctx.cubes ctx.types b (B.substTerm ctx.cubes (.single a)))
    (sa : a.checkScope ctx.cubes ctx.types.length = true)
    (sb : b.checkScope ctx.cubes ctx.types.length = true)
    (adm : Admissible ctx.types A (.fst (.pair a b)))
    (both : hints ctx.types (.pair a b) = some (A, B))
    (right : hints ctx.types (.snd (.pair a b)) = some (A, B)) :
    let j := Judgment.convTerm ctx (.snd (.pair a b)) b
      (B.substTerm ctx.cubes (.single (.fst (.pair a b))))
    Derivable L j ∧ (model H hμ hints base).Valid j := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  have aTy := u.erase ok.2.1 rfl
  have c : CheckedContext L (ctx.withTerm A) := .extendContext ok.2.1 aTy (u.scope _)
  have bTy := w.erase c rfl
  have ta := da.erase ok.2.1 rfl rfl
  have tb := db.erase ok.2.1 rfl rfl
  have first : Admissible ctx.types A a := by
    intro l e
    obtain ⟨_, h, _⟩ := adm e
    cases h
  obtain ⟨_, Y, v, z, x, y, _, eb, ep⟩ := computePair (ctx := ctx) s vars u w da db first both
  have e := run_snd (binding right x y) ep
  have law := (ordinalDependentSums hμ.isRegular).components_pair (B := Y) ⟨v, z⟩
  unfold DependentSums.snd DependentSums.fst at e
  erw [law] at e
  have n := instantiate s x v adm (by intro i eq; cases eq)
  exact ⟨.sigmaPairSndBeta aTy bTy ta tb (w.scope _) sa sb, conversion ok (w.natural n y) e eb⟩

private abbrev shift : TermSubst := fun i => .var (i+1)

/-- At the generic argument use the two labels weakened through the
context extension. The second label has its own binder to preserve. -/
def GenericHints (hints : Hints) (Ξ : CubeCtx) (Γ : TyCtx) (A B f : Expr) : Prop :=
  Aligned hints hints Ξ Γ ((.id, A) :: Γ) shift f ∧
  hints ((.id, A) :: Γ) f.atTermVar = some (A.substTerm Ξ shift, B.substTerm Ξ shift.lift)

private abbrev P := ordinalComprehension μ

theorem generic_body (d : Typing H hints Ξ Γ f (.pi A B))
    (u : Form H Γ A l) (w : Form H ((.id, A) :: Γ) B k)
    (s : Slots L H Γ G) (vars : Declarations H hμ Γ G)
    (key : GenericHints hints Ξ Γ A B f)
    {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (x : evaluate H hμ Γ G A = some X)
    (y : evaluate H hμ ((.id, A) :: Γ) (push G X) B = some Y)
    (v : Section (ordinalSplit μ) Y)
    (e : run H hμ hints Γ G f = some ⟨(ordinalDependentProducts hμ).form X Y,
      (ordinalDependentProducts hμ).intro v⟩) :
    run H hμ hints ((.id, A) :: Γ) (push G X) f.atTermVar = some ⟨Y, v⟩ := by
  have ext : Slots L H _ _ := extend_slots s x
  have ann : MapsCodes Γ ((.id, A) :: Γ) Nat.succ := by intro i j h; exact h
  have r := Renames.drop G X
  have m := Moves.renaming r s ext ann
  have wx := u.natural (Ξ := Ξ) m x
  have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
  have rf := (d.rename vars s ext r ann key.1 e).trans (congrArg some
    (pull_lam (hμ := hμ) (G := G) (F := push G X) (X := X) (Y := Y) X.display.proj v))
  have arg : run H hμ hints ((.id, A) :: Γ) (push G X) (.var 0) = some (top X) := rfl
  have app := run_app (f := f.renameTerm Nat.succ) (a := .var 0) (binding key.2 wx wy) rf arg
  have law := (ordinalDependentProducts hμ).beta
    (P.reindex (P.square X.display.proj X).map v) (P.generic X)
  erw [law] at app
  have eq : pull (P.generic X).val (pull (P.square X.display.proj X).map
      (⟨Y, v⟩ : Entry μ X.display.total)) = ⟨Y, v⟩ := by
    have diag : (P.generic X).val ≫ (P.square X.display.proj X).map =
        𝟙 X.display.total := P.pair_generic X
    erw [← pull_comp, diag]
    exact pull_id _
  exact app.trans (congrArg some eq)

/-- The η induction step. Its premise compares the actual applications
in the extended telescope, including the generic section. -/
theorem piEta (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (u : Form H ctx.types A l) (w : Form H ((.id, A) :: ctx.types) B k)
    (df : Typing H hints ctx.cubes ctx.types f (.pi A B))
    (dg : Typing H hints ctx.cubes ctx.types g (.pi A B))
    (kf : GenericHints hints ctx.cubes ctx.types A B f)
    (kg : GenericHints hints ctx.cubes ctx.types A B g)
    (ih : let j := Judgment.termEq (ctx.withTerm A) f.atTermVar g.atTermVar B
          Derivable L j ∧ (model H hμ hints base).Valid j) :
    let j := Judgment.termEq ctx f g (.pi A B)
    Derivable L j ∧ (model H hμ hints base).Valid j := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  have aTy := u.erase ok.2.1 rfl
  have c : CheckedContext L (ctx.withTerm A) := .extendContext ok.2.1 aTy (u.scope _)
  refine ⟨.piEta aTy (w.erase c rfl) (df.erase ok.2.1 rfl rfl) (dg.erase ok.2.1 rfl rfl)
    ih.1, ?_⟩
  obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
  have ext : Slots L H _ _ := extend_slots s x
  obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) ext
  obtain ⟨_, cf⟩ := df.compute s vars
  obtain ⟨_, cg⟩ := dg.compute s vars
  obtain ⟨v, ef⟩ := cf.atType (pi_eval x y)
  obtain ⟨z, eg⟩ := cg.atType (pi_eval x y)
  let D := ordinalDependentProducts hμ
  have fv := ef
  have gz := eg
  erw [← D.intro_body v] at fv
  erw [← D.intro_body z] at gz
  have a : Computes H hμ hints (ctx.withTerm A).types (push G X) f.atTermVar B
      ⟨Y, D.body v⟩ := ⟨y, generic_body df u w s vars kf x y _ fv⟩
  have b : Computes H hμ hints (ctx.withTerm A).types (push G X) g.atTermVar B
      ⟨Y, D.body z⟩ := ⟨y, generic_body dg u w s vars kg x y _ gz⟩
  have t : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G := ok.1
  have e : (model H hμ hints base).interpCtx (ctx.withTerm A) = some (push G X) := by
    change telescope H hμ (base ctx.cubes ctx.topes) ((.id, A) :: ctx.types) = _
    rw [telescope, t, Option.bind_some, x, Option.map_some]
  have eq : D.body v = D.body z :=
    (model H hμ hints base).term_eq_of_valid (t := f.atTermVar) (u := g.atTermVar) (A := B)
      ih.2 e y a.denotes b.denotes
  have vz := (D.intro_body v).symm.trans ((congrArg D.intro eq).trans (D.intro_body z))
  subst z
  exact conversion ok (pi_eval x y) ef eg

/-- A fragment of typed equality derivations. The recursive η premise
belongs to this same syntax-indexed family in the extended context. -/
inductive Comparison (H : OrdinalHierarchy μ L.height) (hints : Hints) (Ξ : CubeCtx) :
    TyCtx → Expr → Expr → Expr → Prop where
  | refl {Γ : TyCtx} {a A : Expr} : Typing H hints Ξ Γ a A → Comparison H hints Ξ Γ a a A
  | symm {Γ : TyCtx} {a b A : Expr} :
      Comparison H hints Ξ Γ a b A → Comparison H hints Ξ Γ b a A
  | trans {Γ : TyCtx} {a b c A : Expr} :
      Comparison H hints Ξ Γ a b A → Comparison H hints Ξ Γ b c A → Comparison H hints Ξ Γ a c A
  | piBeta {Γ : TyCtx} {A B a b : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ ((.id, A) :: Γ) b B → Typing H hints Ξ Γ a A →
      a.checkScope Ξ Γ.length = true → Admissible Γ A a →
      hints Γ (.app (.lam A b) a) = some (A, B) →
      Portable hints hints Ξ Γ a → Aligned hints hints Ξ ((.id, A) :: Γ) Γ (.single a) b →
      Comparison H hints Ξ Γ (.app (.lam A b) a) (b.substTerm Ξ (.single a))
        (B.substTerm Ξ (.single a))
  | piEta {Γ : TyCtx} {A B f g : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ f (.pi A B) → Typing H hints Ξ Γ g (.pi A B) →
      GenericHints hints Ξ Γ A B f → GenericHints hints Ξ Γ A B g →
      Comparison H hints Ξ ((.id, A) :: Γ) f.atTermVar g.atTermVar B →
      Comparison H hints Ξ Γ f g (.pi A B)
  | sigmaEta {Γ : TyCtx} {A B p : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ p (.sigma A B) →
      hints Γ (.fst p) = some (A, B) → hints Γ (.snd p) = some (A, B) →
      hints Γ (.pair (.fst p) (.snd p)) = some (A, B) →
      Comparison H hints Ξ Γ (.pair (.fst p) (.snd p)) p (.sigma A B)

  | sigmaFstBeta {Γ : TyCtx} {A B a b : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ a A → Typing H hints Ξ Γ b (B.substTerm Ξ (.single a)) →
      Admissible Γ A a → hints Γ (.pair a b) = some (A, B) →
      hints Γ (.fst (.pair a b)) = some (A, B) →
      Comparison H hints Ξ Γ (.fst (.pair a b)) a A
  | sigmaSndBeta {Γ : TyCtx} {A B a b : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ a A → Typing H hints Ξ Γ b (B.substTerm Ξ (.single a)) →
      a.checkScope Ξ Γ.length = true → b.checkScope Ξ Γ.length = true →
      Admissible Γ A (.fst (.pair a b)) → hints Γ (.pair a b) = some (A, B) →
      hints Γ (.snd (.pair a b)) = some (A, B) →
      Comparison H hints Ξ Γ (.snd (.pair a b)) b (B.substTerm Ξ (.single (.fst (.pair a b))))

theorem valid_trans {c : Expr} (I : PartialInterpretation (ordinary μ) L)
    (p : I.Valid (.termEq ctx a b A)) (q : I.Valid (.termEq ctx b c A)) :
    I.Valid (.termEq ctx a c A) := by
  obtain ⟨G, ok, X, x, v, ha, hb⟩ := p
  obtain ⟨F, ok', Y, y, w, hb', hc⟩ := q
  have e := Option.some.inj (ok.1.symm.trans ok'.1)
  subst F
  have eq := Option.some.inj (x.symm.trans y)
  subst Y
  have ev := I.termDenotes_unique hb hb'
  subst w
  exact ⟨G, ok, X, x, v, ha, hc⟩

theorem Comparison.sound (d : Comparison H hints Ξ Γ a b A)
    (tel : Telescope H Γ) (t : ctx.types = Γ) (e : ctx.cubes = Ξ)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true) :
    Derivable L (.termEq ctx a b A) ∧ (model H hμ hints base).Valid (.termEq ctx a b A) := by
  induction d generalizing ctx with
  | refl d =>
    subst_vars
    obtain ⟨r, G, ok, X, x, v, a⟩ := d.sound (hμ := hμ) (base := base) tel faces
    exact ⟨.termEqStep r r (.termRefl r), G, ok, X, x, v, a, a⟩
  | symm _ ih =>
    obtain ⟨r, G, ok, X, x, v, a, b⟩ := ih tel t e faces
    exact ⟨.termSymm r, G, ok, X, x, v, b, a⟩
  | trans _ _ i j =>
    obtain ⟨r, a⟩ := i tel t e faces
    obtain ⟨s, b⟩ := j tel t e faces
    exact ⟨.termTrans r s, valid_trans _ a b⟩
  | piBeta u w db da sa adm key coh align =>
    subst_vars
    have q := Terms.piBeta (ctx := ctx) (hμ := hμ) (base := base)
      tel faces u w db da sa adm key coh align
    have c := tel.checked (ctx := ctx) rfl faces
    have ta := da.erase c rfl rfl
    have r := (Typing.lam u w db).erase c rfl rfl
    have tb := db.erase (.extendContext c (u.erase c rfl) (u.scope _)) rfl rfl
    exact ⟨.termEqStep (.piApp r ta) (.piBetaRhs tb ta sa) q.1, q.2⟩
  | piEta u w df dg kf kg _ ih =>
    subst_vars
    exact Terms.piEta tel faces u w df dg kf kg
      (ih (ctx := ctx.withTerm _) (.extend tel u) rfl rfl faces)
  | sigmaEta u w dp left right both =>
    subst_vars
    exact Terms.sigmaEta tel faces u w dp left right both
  | sigmaFstBeta u w da db adm both left =>
    subst_vars
    have q := Terms.sigmaFstBeta (ctx := ctx) (hμ := hμ) (base := base)
      tel faces u w da db adm both left
    have c := tel.checked (ctx := ctx) rfl faces
    have aTy := u.erase c rfl
    have bTy := w.erase (.extendContext c aTy (u.scope _)) rfl
    have ta := da.erase c rfl rfl
    have tb := db.erase c rfl rfl
    have p := Derivable.sigmaPair aTy bTy ta tb
    exact ⟨.termEqStep (.sigmaFst p) ta q.1, q.2⟩
  | sigmaSndBeta u w da db sa sb adm both right =>
    subst_vars
    have q := Terms.sigmaSndBeta (ctx := ctx) (hμ := hμ) (base := base)
      tel faces u w da db sa sb adm both right
    have c := tel.checked (ctx := ctx) rfl faces
    have aTy := u.erase c rfl
    have bTy := w.erase (.extendContext c aTy (u.scope _)) rfl
    have ta := da.erase c rfl rfl
    have tb := db.erase c rfl rfl
    have p := Derivable.sigmaPair aTy bTy ta tb
    exact ⟨.termEqStep (.sigmaSnd p)
      (.sigmaSndBetaRhs aTy bTy ta tb (w.scope _) sa sb) q.1, q.2⟩

/-- Even when the raw contractum uses conversion, there is a typed
representative in the comparison class to which term naturality applies. -/
private theorem representative (d : Comparison H hints Ξ Γ a b A) :
    ∃ r, Typing H hints Ξ Γ r A ∧ Comparison H hints Ξ Γ r a A := by
  induction d with
  | refl t => exact ⟨_, t, .refl t⟩
  | symm d ih =>
    obtain ⟨r, t, e⟩ := ih
    exact ⟨r, t, .trans e d⟩
  | trans _ _ ih _ => exact ih
  | piBeta u w db da _ adm key _ _ =>
    have t := Typing.app u w (.lam u w db) da adm key
    exact ⟨_, t, .refl t⟩
  | piEta _ _ df _ _ _ _ _ => exact ⟨_, df, .refl df⟩
  | sigmaEta u w dp left right both => exact ⟨_, dp, .symm (.sigmaEta u w dp left right both)⟩
  | sigmaFstBeta u w da db adm both left =>
    have t := Typing.fst u w (.pair u w da db adm both) left
    exact ⟨_, t, .refl t⟩
  | sigmaSndBeta u w da db _ _ adm both right =>
    have t := Typing.snd u w (.pair u w da db (by
      intro l e
      obtain ⟨_, h, _⟩ := adm e
      cases h) both) adm right
    exact ⟨_, t, .refl t⟩

private theorem along (d : Comparison H hints ctx.cubes ctx.types a b A)
    (tel : Telescope H ctx.types) (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    {v : Entry μ G.1} (c : Computes H hμ hints ctx.types G a A v)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G) :
    (model H hμ hints base).TermDenotes ctx G v.1 b v.2 := by
  obtain ⟨F, ok, X, x, z, ha, hb⟩ := (d.sound (ctx := ctx) (base := base) (hμ := hμ)
    tel rfl rfl faces).2
  have eq := Option.some.inj (ok.1.symm.trans e)
  subst F
  have ex := Option.some.inj (x.symm.trans c.type)
  subst X
  have ez := (model H hμ hints base).termDenotes_unique ha c.denotes
  subst z
  exact hb

/-- Re-evaluate both sides in both telescopes. The chosen full entry
at the changed base is the pullback of the common original entry. -/
theorem Comparison.tests (d : Comparison H hints ctx.cubes ctx.types a b A)
    (tel : Telescope H ctx.types) (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    {base' : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    (g : base' ctx.cubes ctx.topes ⟶ base ctx.cubes ctx.topes) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ base ctx.cubes ctx.topes)
      (q : F.1 ⟶ base' ctx.cubes ctx.topes),
      telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G ∧
      telescope H hμ (base' ctx.cubes ctx.topes) ctx.types = some F ∧
      Projects _ G p ∧ Projects _ F q ∧ σ ≫ p = q ≫ g ∧
      ∃ v : Entry μ G.1,
        evaluate H hμ ctx.types G A = some v.1 ∧
        (model H hμ hints base).TermDenotes ctx G v.1 a v.2 ∧
        (model H hμ hints base).TermDenotes ctx G v.1 b v.2 ∧
        evaluate H hμ ctx.types F A = some (pull σ v).1 ∧
        (model H hμ hints base').TermDenotes ctx F (pull σ v).1 a (pull σ v).2 ∧
        (model H hμ hints base').TermDenotes ctx F (pull σ v).1 b (pull σ v).2 := by
  obtain ⟨_, t, h⟩ := representative d
  obtain ⟨G, F, σ, p, q, e, f, u, w, eq, v, c, c'⟩ := t.tests (hμ := hμ) tel g
  exact ⟨G, F, σ, p, q, e, f, u, w, eq, v, c.type, along h tel faces c e,
    along (.trans h d) tel faces c e, c'.type, along h tel faces c' f,
    along (.trans h d) tel faces c' f⟩

end
end RzkBridge.Direct.Terms
