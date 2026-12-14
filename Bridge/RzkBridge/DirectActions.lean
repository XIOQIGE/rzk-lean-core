import RzkBridge.DirectWorld

/-!
# Ordinary substitutions for annotated direct derivations

A context test changes the horizontal base and lifts the whole ordinary
telescope. Substitutions act on classifiers and sections and transport both
endpoints of comparisons, including the contractum of a β step.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Tests

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} (W : World μ L) (ctx : Context)

abbrev here := W.base ctx.cubes ctx.topes
abbrev evaluated (B : BisimplicialSet.{u}) (G : Tel μ) :=
  telescope W.H W.large B ctx.types = some G

def ContextLaw : Prop :=
  ∀ {D : BisimplicialSet.{u}} (g : D ⟶ here W ctx),
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ here W ctx) (q : F.1 ⟶ D),
      evaluated W ctx (here W ctx) G ∧ evaluated W ctx D F ∧
      Projects _ G p ∧ Projects _ F q ∧ σ ≫ p = q ≫ g ∧
      Renames G F id σ ∧ Moves W.H ctx.types ctx.types G F Expr.var σ

def FamilyLaw (A : Expr) (l : Level) : Prop :=
  ∀ {δ : Context} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1},
    Moves W.H ctx.types δ.types G F t σ →
    ∃ (h : L.Allows l) (a : W.H.Code G.1 (index L l h)),
      W.formed.TermDenotes ctx G ((W.H.family (index L l h)).U G.1) A a ∧
      W.formed.TermDenotes δ F ((W.H.family (index L l h)).U F.1)
        (A.substTerm ctx.cubes t) (W.H.subst σ a) ∧
      W.formed.interpType ctx G A = some (W.H.decode _ a) ∧
      W.formed.interpType δ F (A.substTerm ctx.cubes t) =
        some ((W.H.decode _ a).reindex σ)

def SectionLaw (a A : Expr) : Prop :=
  ∀ {Δ : TyCtx} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1} {keys : Hints},
    evaluated W ctx (here W ctx) G →
    Moves W.H ctx.types Δ G F t σ → Images W.H W.large keys G F Δ t σ →
    Aligned W.hints keys ctx.cubes ctx.types Δ t a →
    ∃ z : Entry μ G.1, Computes W.H W.large W.hints ctx.types G a A z ∧
      Computes W.H W.large keys Δ F (a.substTerm ctx.cubes t) (A.substTerm ctx.cubes t) (pull σ z)

variable {W ctx} {a b A : Expr} {l : Level}

theorem contexts (p : Telescope W.H ctx.types) : ContextLaw W ctx :=
  fun g => p.change g

theorem families (d : Form W.H ctx.types A l) : FamilyLaw W ctx A l :=
  fun m => d.classify_natural m

private theorem single {Γ : TyCtx} {G : Tel μ} (s : Slots L W.H Γ G)
    (h : Admissible Γ A a) : CodeImages L ((.id, A) :: Γ) Γ (.single a) := by
  intro i l q
  cases i with
  | zero =>
    have eq : A = Expr.univ l := by simpa using q
    obtain ⟨j, rfl, hj⟩ := h eq
    obtain ⟨w⟩ := s hj
    exact (PrincipalLevel.var hj).universeType w.allowed
  | succ i =>
    obtain ⟨w⟩ := s (k := i) q
    exact (PrincipalLevel.var (i := i) q).universeType w.allowed

/-- A typed term's result type is stable even for binders for which
the derivation does not select a common universe for the whole type. -/
theorem result {Δ : TyCtx} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1}
    {X : RealizedTable μ μ G.1}
    (d : Typing W.H W.hints ctx.cubes ctx.types a A)
    (vars : Declarations W.H W.large ctx.types G) (m : Moves W.H ctx.types Δ G F t σ)
    (e : evaluate W.H W.large ctx.types G A = some X) :
    evaluate W.H W.large Δ F (A.substTerm ctx.cubes t) = some (X.reindex σ) := by
  cases d with
  | var hit =>
    obtain ⟨_, _, u, _, _⟩ := vars hit
    exact u.natural m e
  | fst u _ _ _ => exact u.natural m e
  | app _ v _ _ h _ | snd _ v _ h _ =>
    exact (v.substitute (Ξ := ctx.cubes) (single (W := W) m.src h)).natural m e
  | lam u v _ | pair u v _ _ _ _ =>
    obtain ⟨_, Y, x, _⟩ := u.compute (hμ := W.large) m.src
    obtain ⟨_, Z, y, _⟩ := v.compute (hμ := W.large) (extend_slots m.src x)
    rw [evaluate, x, Option.bind_some, y, Option.map_some, Option.some.injEq] at e
    subst X
    have w := u.natural (Ξ := ctx.cubes) m x
    have b := v.natural (Ξ := ctx.cubes) (m.lift u x w) y
    rw [Expr.substTerm, evaluate, w, Option.bind_some, b, Option.map_some]
    first | rw [RealizedTable.pi_reindex] | rw [RealizedTable.sigma_reindex]
    rfl

theorem sections (p : Telescope W.H ctx.types) (d : Typing W.H W.hints ctx.cubes ctx.types a A) :
    SectionLaw W ctx a A := by
  intro Δ G F t σ keys e m images align
  obtain ⟨G', e', _, s, vars⟩ := p.compute (hμ := W.large) (here W ctx)
  have eq := Option.some.inj (e'.symm.trans e)
  subst G'
  obtain ⟨z, c⟩ := d.compute s vars
  exact ⟨z, c, result (W := W) (ctx := ctx) d vars m c.type, d.action vars m images align c.term⟩


section Comparison

variable {H : OrdinalHierarchy μ L.height} {hμ : μ.IsInaccessible}
    {Ξ : CubeCtx} {Γ Δ Θ : TyCtx} {G F E : Tel μ} {σ : F.1 ⟶ G.1} {τ : E.1 ⟶ F.1}
    {t r : TermSubst} {hints keys : Hints}

abbrev thenSub (Ξ : CubeCtx) (t r : TermSubst) : TermSubst :=
  fun i => (t i).substTerm Ξ r

theorem compose (hμ : μ.IsInaccessible) (Ξ : CubeCtx)
    (m : Moves H Γ Δ G F t σ) (n : Moves H Δ Θ F E r τ) :
    Moves H Γ Θ G E (thenSub Ξ t r) (τ ≫ σ) := by
  refine ⟨m.src, n.dst, fun _ _ e => n.codes.substitute (m.codes e) Ξ, ?_⟩
  intro i l e v
  have p := m.codes e
  have a := m.decoded e v
  rw [← basic_eval (hμ := hμ) p] at a
  have b := n.basic (Ξ := Ξ) p a
  rw [basic_eval (n.codes.substitute p Ξ), ← RealizedTable.reindex_comp] at b
  exact b

private theorem subRename (a : Expr) (Ξ : CubeCtx) (ρ : TermRenaming) :
    a.substTerm Ξ (fun i => .var (ρ i)) = a.renameTerm ρ := by
  rw [← Expr.substTerm_id (a.renameTerm ρ) Ξ, Expr.substTerm_renameTerm]

theorem imagesRename (u : Images H hμ keys G F Δ t σ) {ρ : TermRenaming}
    (v : Renames F E ρ τ) (a : MapsCodes Δ Θ ρ) :
    Images H hμ keys G E Θ (fun i => (t i).renameTerm ρ) (τ ≫ σ) := by
  intro i z hit V Λ η f s w b
  rw [Expr.renameTerm_comp, pull_comp]
  have q := u hit s (v.comp w) (a.comp b)
  rw [pull_comp] at q
  exact q


def Below (hints keys : Hints) (Ξ : CubeCtx) (Γ Δ : TyCtx) (t : TermSubst) (a : Expr) : Prop :=
  ∀ ⦃Θ : TyCtx⦄ ⦃ρ : TermRenaming⦄, MapsCodes Δ Θ ρ →
    Aligned hints keys Ξ Γ Θ (fun i => (t i).renameTerm ρ) a

theorem insert {X : RealizedTable μ μ G.1} {v : Section (ordinalSplit μ) X}
    (vars : Declarations H hμ Γ G) (m : Moves H Γ Δ G F t σ)
    (images : Images H hμ keys G F Δ t σ) (d : Typing H hints Ξ Γ a A)
    (align : Below hints keys Ξ Γ Δ t a)
    (ev : run H hμ hints Γ G a = some ⟨X, v⟩) :
    Images H hμ keys (push G X) F Δ (thenSub Ξ (.single a) t) (σ ≫ v.val) := by
  intro i z e E Θ ρ τ s ren codes
  cases i with
  | zero =>
    have eq : top X = z := Option.some.inj e
    have n := compose hμ Ξ m (Moves.renaming ren m.dst s codes)
    have tEq : thenSub Ξ t (fun i => .var (ρ i)) = fun i => (t i).renameTerm ρ :=
      funext fun i => subRename (t i) Ξ ρ
    rw [tEq] at n
    erw [← eq, pull_comp, top_section, ← pull_comp]
    change run H hμ keys Θ E ((a.substTerm Ξ t).renameTerm ρ) = _
    rw [Expr.renameTerm_substTerm]
    exact d.action vars n (imagesRename images ren codes) (align codes) ev
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨b, hb, rfl⟩ := e
    have eq : pull v.val (pull X.display.proj b) = b := by
      erw [← pull_comp]
      exact (congrArg (fun f => pull f b) v.property).trans (pull_id b)
    erw [pull_comp, eq]
    exact images hb s ren codes

/-- A comparison endpoint can be an ordinary term, a pair expanded
by η, or the contractum of a dependent application. Keep the syntax needed to transport its hints. -/
inductive Route (H : OrdinalHierarchy μ L.height) (hints : Hints) (Ξ : CubeCtx)
    (Γ : TyCtx) : Expr → Type where
  | term {a A : Expr} : Typing H hints Ξ Γ a A → Route H hints Ξ Γ a
  | eta {A B p : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k → Typing H hints Ξ Γ p (.sigma A B) →
      hints Γ (.fst p) = some (A, B) → hints Γ (.snd p) = some (A, B) →
      hints Γ (.pair (.fst p) (.snd p)) = some (A, B) →
      Route H hints Ξ Γ (.pair (.fst p) (.snd p))
  | beta {a A b B : Expr} {l : Level} :
      Form H Γ A l → Typing H hints Ξ ((.id, A) :: Γ) b B → Typing H hints Ξ Γ a A →
      Admissible Γ A a → Portable hints hints Ξ Γ a →
      Aligned hints hints Ξ ((.id, A) :: Γ) Γ (.single a) b →
      Route H hints Ξ Γ (b.substTerm Ξ (.single a))

def Fits (keys : Hints) (Δ : TyCtx) (t : TermSubst) :
    {a : Expr} → Route H hints Ξ Γ a → Prop
  | a, .term _ => Aligned hints keys Ξ Γ Δ t a
  | _, @Route.eta _ _ _ _ _ _ _ _ p _ _ _ _ _ _ _ _ =>
    Aligned hints keys Ξ Γ Δ t (.pair (.fst p) (.snd p))
  | _, @Route.beta _ _ _ _ _ _ a A b _ _ _ _ _ _ _ _ =>
    Below hints keys Ξ Γ Δ t a ∧ Aligned hints keys Ξ ((.id, A) :: Γ) Δ (thenSub Ξ (.single a) t) b


theorem Route.transport (d : Route H hints Ξ Γ a)
    (s : Slots L H Γ G) (vars : Declarations H hμ Γ G) :
    ∃ z : Entry μ G.1, run H hμ hints Γ G a = some z ∧
      ∀ {Δ : TyCtx} {F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1} {keys : Hints},
      Moves H Γ Δ G F t σ → Images H hμ keys G F Δ t σ → Fits keys Δ t d →
        run H hμ keys Δ F (a.substTerm Ξ t) = some (pull σ z) := by
  cases d with
  | term u =>
    obtain ⟨z, c⟩ := u.compute s vars
    exact ⟨z, c.term, fun m images fit => u.action vars m images fit c.term⟩
  | beta u db da adm coh align =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    have ext : Slots L H _ _ := extend_slots s x
    have next := vars.extend s u x
    obtain ⟨z, cb⟩ := db.compute ext next
    obtain ⟨_, ca⟩ := da.compute s vars
    obtain ⟨v, ea⟩ := ca.atType x
    have n := instantiate s x v adm (by intro i eq; rw [eq] at ea; exact ea)
    refine ⟨_, db.action next n (Images.single da vars s coh ea) align cb.term, ?_⟩
    intro Δ F t σ keys m images fit
    rw [Expr.substTerm_comp, ← pull_comp]
    exact db.action next (compose hμ Ξ n m)
      (insert vars m images da fit.1 ea) fit.2 cb.term
  | eta u w dp left right both =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, cp⟩ := dp.compute s vars
    obtain ⟨v, e⟩ := cp.atType (sigma_eval x y)
    let S := ordinalDependentSums hμ.isRegular
    have eq := run_pair (binding both x y) (run_fst (binding left x y) e)
      (run_snd (binding right x y) e)
    erw [S.pair_components v] at eq
    refine ⟨_, eq, ?_⟩
    intro Δ F t σ keys m images fit
    simp only [Fits, Aligned] at fit
    have wx := u.natural (Ξ := Ξ) m x
    have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
    have r := dp.action vars m images fit.2.1.2 e
    let P := ordinalComprehension μ
    let v' := (P.reindex σ v).transport (S.form_reindex σ X Y)
    have moved : pull σ (μ := μ) ⟨_, v⟩ =
        ⟨S.form (X.reindex σ) (Y.reindex (P.square σ X).map), v'⟩ := pack _ rfl
    have next := r.trans (congrArg some moved)
    have pair := run_pair (binding (fit.1 both) wx wy)
      (run_fst (binding (fit.2.1.1 left) wx wy) next)
      (run_snd (binding (fit.2.2.1 right) wx wy) next)
    erw [S.pair_components v'] at pair
    rw [moved]
    exact pair


theorem routes (d : Comparison H hints Ξ Γ a b A) :
    Nonempty (Route H hints Ξ Γ a) ∧ Nonempty (Route H hints Ξ Γ b) ∧
      ∃ r, Typing H hints Ξ Γ r A := by
  induction d with
  | refl t => exact ⟨⟨.term t⟩, ⟨.term t⟩, _, t⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | trans _ _ ih j => exact ⟨ih.1, j.2.1, ih.2.2⟩
  | piBeta u w db da _ adm key coh align =>
    have t := Typing.app u w (.lam u w db) da adm key
    exact ⟨⟨.term t⟩, ⟨.beta u db da adm coh align⟩, _, t⟩
  | piEta _ _ df dg _ _ _ _ => exact ⟨⟨.term df⟩, ⟨.term dg⟩, _, df⟩
  | sigmaEta u w dp left right both =>
    exact ⟨⟨.eta u w dp left right both⟩, ⟨.term dp⟩, _, dp⟩
  | sigmaFstBeta u w da db adm both left =>
    have t := Typing.fst u w (.pair u w da db adm both) left
    exact ⟨⟨.term t⟩, ⟨.term da⟩, _, t⟩
  | sigmaSndBeta u w da db _ _ adm both right =>
    have t := Typing.snd u w (.pair u w da db (by
      intro l e
      obtain ⟨_, h, _⟩ := adm e
      cases h) both) adm right
    exact ⟨⟨.term t⟩, ⟨.term db⟩, _, t⟩


private def Runs (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) (Γ : TyCtx) (a A : Expr) : Prop :=
  ∀ {G : Tel μ}, Slots L H Γ G → Declarations H hμ Γ G →
    ∃ z, Computes H hμ hints Γ G a A z

private theorem runs (d : Typing H hints Ξ Γ a A) : Runs H hμ hints Γ a A :=
  fun s v => d.compute s v

/-- Even endpoint conversions with no syntactic typing in the ordinary
grammar compute the full entry at the stated (unreduced) result type. -/
private theorem exactTypes (d : Comparison H hints Ξ Γ a b A) :
    Runs H hμ hints Γ a A ∧ Runs H hμ hints Γ b A := by
  induction d with
  | refl t => exact ⟨runs t, runs t⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih j => exact ⟨ih.1, j.2⟩
  | piEta _ _ df dg _ _ _ _ => exact ⟨runs df, runs dg⟩
  | piBeta u w db da _ adm key coh align =>
    refine ⟨runs (.app u w (.lam u w db) da adm key), ?_⟩
    intro G s vars
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    have next := vars.extend s u x
    obtain ⟨_, cb⟩ := db.compute (extend_slots s x) next
    obtain ⟨_, ca⟩ := da.compute s vars
    obtain ⟨v, ea⟩ := ca.atType x
    have n := instantiate s x v adm (by intro i eq; rw [eq] at ea; exact ea)
    exact ⟨_, w.natural n cb.type,
      db.action next n (Images.single da vars s coh ea) align cb.term⟩
  | sigmaEta u w dp left right both =>
    refine ⟨?_, runs dp⟩
    intro G s vars
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, cp⟩ := dp.compute s vars
    obtain ⟨v, e⟩ := cp.atType (sigma_eval x y)
    exact ⟨_, sigma_eval x y, run_pair (binding both x y) (run_fst (binding left x y) e)
      (run_snd (binding right x y) e)⟩
  | sigmaFstBeta u w da db adm both left =>
    exact ⟨runs (.fst u w (.pair u w da db adm both) left), runs da⟩
  | @sigmaSndBeta Γ A B a b l k u w da db _ _ adm both right =>
    have admA : Admissible Γ A a := by
      intro l e
      obtain ⟨_, h, _⟩ := adm e
      cases h
    have first := Typing.pair u w da db admA both
    refine ⟨runs (.snd u w first adm right), ?_⟩
    intro G s vars
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, ca⟩ := da.compute s vars
    obtain ⟨v, ea⟩ := ca.atType x
    have n := instantiate s x v adm (by intro i eq; cases eq)
    have old := instantiate s x v admA (by intro i eq; rw [eq] at ea; exact ea)
    obtain ⟨_, cb⟩ := db.compute s vars
    obtain ⟨z, ez⟩ := cb.atType (w.natural old y)
    exact ⟨_, w.natural n y, ez⟩

end Comparison


/-- There are actual routes on both sides. Any pair of routes whose
labels are preserved suffices to compute the same full entry after
substitution. The action is required for every such pair. -/
def EqualityLaw (W : World μ L) (ctx : Context) (a b A : Expr) : Prop :=
  Nonempty (Route W.H W.hints ctx.cubes ctx.types a) ∧
  Nonempty (Route W.H W.hints ctx.cubes ctx.types b) ∧
  ∀ (left : Route W.H W.hints ctx.cubes ctx.types a)
    (right : Route W.H W.hints ctx.cubes ctx.types b),
    ∀ {Δ : TyCtx} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1} {keys : Hints},
    evaluated W ctx (here W ctx) G →
    Moves W.H ctx.types Δ G F t σ → Images W.H W.large keys G F Δ t σ →
    Fits keys Δ t left → Fits keys Δ t right →
    ∃ z : Entry μ G.1,
      Computes W.H W.large W.hints ctx.types G a A z ∧
      Computes W.H W.large W.hints ctx.types G b A z ∧
      Computes W.H W.large keys Δ F (a.substTerm ctx.cubes t) (A.substTerm ctx.cubes t) (pull σ z) ∧
      Computes W.H W.large keys Δ F (b.substTerm ctx.cubes t) (A.substTerm ctx.cubes t) (pull σ z)

private theorem identify {G : Tel μ} {X : RealizedTable μ μ G.1}
    {v : Section (ordinalSplit μ) X} {z : Entry μ G.1}
    (x : evaluate W.H W.large ctx.types G A = some X)
    (e : W.typed.TermDenotes ctx G X a v)
    (c : Computes W.H W.large W.hints ctx.types G a A z) :
    z = ⟨X, v⟩ := by
  obtain ⟨Y, w⟩ := z
  have eq : Y = X := Option.some.inj (c.type.symm.trans x)
  subst Y
  have h : w = v := W.typed.termDenotes_unique c.denotes e
  rw [h]

theorem comparisons (p : Telescope W.H ctx.types)
    (scope : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (d : Comparison W.H W.hints ctx.cubes ctx.types a b A) :
    EqualityLaw W ctx a b A := by
  obtain ⟨la, rb, _, typed⟩ := routes d
  refine ⟨la, rb, ?_⟩
  intro left right Δ G F t σ keys e m images l r
  obtain ⟨G', ok, _, vars⟩ := p.ready (hμ := W.large) (base := W.base) scope
  have eq := Option.some.inj (ok.1.symm.trans e)
  subst G'
  obtain ⟨G', ready, X, x, v, ha, hb⟩ := (d.sound (ctx := ctx) (hμ := W.large)
    (base := W.base) p rfl rfl scope).2
  have eq := Option.some.inj (ready.1.symm.trans e)
  subst G'
  obtain ⟨z, ca⟩ := (exactTypes d).1 m.src vars
  obtain ⟨w, cb⟩ := (exactTypes d).2 m.src vars
  have za := identify (W := W) x ha ca
  have wb := identify (W := W) x hb cb
  subst z w
  obtain ⟨z, ez, act⟩ := left.transport m.src vars
  obtain ⟨w, ew, act'⟩ := right.transport m.src vars
  have za := Option.some.inj (ez.symm.trans ca.term)
  have wb := Option.some.inj (ew.symm.trans cb.term)
  subst z w
  have f := result (W := W) (ctx := ctx) typed vars m ca.type
  exact ⟨_, ca, cb, ⟨f, act m images l⟩, f, act' m images r⟩


theorem Fits.id {Γ : TyCtx} {Ξ : CubeCtx} {hints : Hints}
    (d : Route W.H hints Ξ Γ a) : Fits hints Γ Expr.var d := by
  cases d with
  | term _ | eta _ _ _ _ _ _ => exact Aligned.refl _ _ _ _
  | @beta a A b B _ _ _ _ _ coh align =>
    have eq : thenSub Ξ (.single a) Expr.var = .single a :=
      funext fun i => Expr.substTerm_id _ _
    rw [Fits, eq]
    exact ⟨by intro Θ ρ e; exact coh e, align⟩

theorem EqualityLaw.tests (t : ContextLaw W ctx) (d : EqualityLaw W ctx a b A)
    {D : BisimplicialSet.{u}} (g : D ⟶ here W ctx) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ here W ctx) (q : F.1 ⟶ D),
      evaluated W ctx (here W ctx) G ∧ evaluated W ctx D F ∧
      Projects _ G p ∧ Projects _ F q ∧ σ ≫ p = q ≫ g ∧
      ∃ z : Entry μ G.1,
        Computes W.H W.large W.hints ctx.types G a A z ∧
        Computes W.H W.large W.hints ctx.types G b A z ∧
        Computes W.H W.large W.hints ctx.types F a A (pull σ z) ∧
        Computes W.H W.large W.hints ctx.types F b A (pull σ z) := by
  obtain ⟨G, F, σ, p, q, e, f, s, u, h, r, m⟩ := t g
  obtain ⟨⟨x⟩, ⟨y⟩, act⟩ := d
  have a := act x y e m (Images.renaming r) (Fits.id (W := W) x) (Fits.id (W := W) y)
  simp only [Expr.substTerm_id] at a
  exact ⟨G, F, σ, p, q, e, f, s, u, h, a⟩

end
end RzkBridge.Direct.Tests
