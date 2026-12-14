import RzkBridge.DirectFormation

/-!
# Computing ordinary terms with erased binder data

A hint gives the missing domain and family at pair introduction and at
elimination. All term inputs, including variables, come from evaluation
in the selected telescope. A hint never supplies a section.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Terms

open Formation Substitution

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {hμ : μ.IsInaccessible} {Γ Δ : TyCtx} {A B a b f p : Expr} {l k : Level}
    {G F : Tel μ} {Ξ : CubeCtx}

/-- If the binder itself introduces a code, use an actual code variable
as the image. More general term-valued type expressions require a larger
grammar of families. -/
def Admissible (Γ : TyCtx) (A a : Expr) : Prop :=
  ∀ ⦃l : Level⦄, A = .univ l → ∃ i, a = .var i ∧ Γ[i]? = some (.id, .univ l)

theorem instantiate (s : Slots L H Γ G) {X : RealizedTable μ μ G.1}
    (e : evaluate H hμ Γ G A = some X) (v : Section (ordinalSplit μ) X)
    (h : Admissible Γ A a)
    (lookup : ∀ ⦃i : ℕ⦄, a = .var i → slot G i = some ⟨X, v⟩) :
    Moves H ((.id, A) :: Γ) Γ (push G X) G (.single a) v.val := by
  refine ⟨extend_slots s e, s, ?_, ?_⟩
  · intro i l q
    cases i with
    | zero =>
      have eq : A = Expr.univ l := by simpa using q
      obtain ⟨j, rfl, hj⟩ := h eq
      obtain ⟨w⟩ := s hj
      exact (PrincipalLevel.var hj).universeType w.allowed
    | succ i =>
      obtain ⟨w⟩ := s (k := i) q
      exact (PrincipalLevel.var (i := i) q).universeType w.allowed
  · intro i l q w
    cases i with
    | zero =>
      have eq : A = Expr.univ l := by simpa using q
      obtain ⟨j, rfl, hj⟩ := h eq
      have hit : top X = (⟨_, w.code⟩ : Entry μ X.display.total) :=
        Option.some.inj w.lookup
      have next := top_section v
      erw [hit, pull_code (H := H)] at next
      let t : Slot L H G j l :=
        ⟨w.allowed, H.subst v.val w.code, (lookup rfl).trans (congrArg some next.symm)⟩
      exact (t.eval hj).trans (congrArg some (H.decode_subst v.val w.code))
    | succ i =>
      have hi : Γ[i]? = some (.id, Expr.univ l) := q
      obtain ⟨t⟩ := s hi
      have eq := Option.some.inj ((w.eval q).symm.trans (t.eval_weaken (A := A) X hi))
      have proj : v.val ≫ X.display.proj = 𝟙 _ := v.property
      erw [eq, ← RealizedTable.reindex_comp, proj, RealizedTable.reindex_id]
      exact t.eval hi

abbrev Hints := TyCtx → Expr → Option (Expr × Expr)

variable (H hμ) (hints : Hints)

private abbrev prodOp := ordinalDependentProducts hμ
private abbrev sumOp := ordinalDependentSums hμ.isRegular

abbrev Family (G : Tel μ) :=
  Σ X : RealizedTable μ μ G.1, RealizedTable μ μ X.display.total

def binder (Γ : TyCtx) (G : Tel μ) (e : Expr) : Option (Family G) :=
  (hints Γ e).bind fun q =>
    (evaluate H hμ Γ G q.1).bind fun X =>
      (evaluate H hμ ((.id, q.1) :: Γ) (push G X) q.2).map fun Y => ⟨X, Y⟩

def run (Γ : TyCtx) (G : Tel μ) : Expr → Option (Entry μ G.1)
  | .var i => slot G i
  | .lam A b => do
      let X ← evaluate H hμ Γ G A
      let d ← run ((.id, A) :: Γ) (push G X) b
      return ⟨(prodOp hμ).form X d.1, (prodOp hμ).intro d.2⟩
  | .app f a => do
      let ⟨X, Y⟩ ← binder H hμ hints Γ G (.app f a)
      let u ← check ((prodOp hμ).form X Y) (← run Γ G f)
      let v ← check X (← run Γ G a)
      return ⟨Y.reindex v.val, (prodOp hμ).apply u v⟩
  | .pair a b => do
      let ⟨X, Y⟩ ← binder H hμ hints Γ G (.pair a b)
      let v ← check X (← run Γ G a)
      let w ← check (Y.reindex v.val) (← run Γ G b)
      return ⟨(sumOp hμ).form X Y, (sumOp hμ).pair ⟨v, w⟩⟩
  | .fst p => do
      let ⟨X, Y⟩ ← binder H hμ hints Γ G (.fst p)
      let z ← check ((sumOp hμ).form X Y) (← run Γ G p)
      return ⟨X, (sumOp hμ).fst z⟩
  | .snd p => do
      let ⟨X, Y⟩ ← binder H hμ hints Γ G (.snd p)
      let z ← check ((sumOp hμ).form X Y) (← run Γ G p)
      return ⟨Y.reindex ((sumOp hμ).fst z).val, (sumOp hμ).snd z⟩
  | _ => none

def model (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) :
    PartialInterpretation (ordinary μ) L :=
  { Formation.model H hμ base with
    interpOtherTerm ctx G T e :=
      match run H hμ hints ctx.types G e with
      | some z => check T z
      | none => (Formation.model H hμ base).interpOtherTerm ctx G T e }

variable {H hμ hints} {ctx : Context} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

theorem binding {e : Expr} {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (u : hints Γ e = some (A, B))
    (x : evaluate H hμ Γ G A = some X)
    (y : evaluate H hμ ((.id, A) :: Γ) (push G X) B = some Y) :
    binder H hμ hints Γ G e = some ⟨X, Y⟩ := by
  simp only [binder, u, x, y, Option.bind_some, Option.map_some]

/-- Ordinary term rules with the binder annotations needed to evaluate
them. The annotations are checked by formation in the same context. -/
inductive Typing (H : OrdinalHierarchy μ L.height) (hints : Hints) (Ξ : CubeCtx) :
    TyCtx → Expr → Expr → Prop where
  | var {Γ : TyCtx} {A : Expr} {i : ℕ} : Γ[i]? = some (.id, A) →
      Typing H hints Ξ Γ (.var i) (annotation A i)
  | lam {Γ : TyCtx} {A B b : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ ((.id, A) :: Γ) b B →
      Typing H hints Ξ Γ (.lam A b) (.pi A B)
  | app {Γ : TyCtx} {A B f a : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ f (.pi A B) → Typing H hints Ξ Γ a A →
      Admissible Γ A a → hints Γ (.app f a) = some (A, B) →
      Typing H hints Ξ Γ (.app f a) (B.substTerm Ξ (.single a))
  | pair {Γ : TyCtx} {A B a b : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ a A → Typing H hints Ξ Γ b (B.substTerm Ξ (.single a)) →
      Admissible Γ A a → hints Γ (.pair a b) = some (A, B) →
      Typing H hints Ξ Γ (.pair a b) (.sigma A B)
  | fst {Γ : TyCtx} {A B p : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ p (.sigma A B) → hints Γ (.fst p) = some (A, B) →
      Typing H hints Ξ Γ (.fst p) A
  | snd {Γ : TyCtx} {A B p : Expr} {l k : Level} :
      Form H Γ A l → Form H ((.id, A) :: Γ) B k →
      Typing H hints Ξ Γ p (.sigma A B) → Admissible Γ A (.fst p) →
      hints Γ (.snd p) = some (A, B) →
      Typing H hints Ξ Γ (.snd p) (B.substTerm Ξ (.single (.fst p)))

theorem Typing.erase (d : Typing H hints Ξ Γ a A)
    (c : CheckedContext L ctx) (e : ctx.types = Γ) (x : ctx.cubes = Ξ) :
    Derivable L (.hasType ctx a A) := by
  induction d generalizing ctx with
  | var h => exact .var c (e.symm ▸ h)
  | lam u v _ i =>
    have s := u.scope ctx.cubes
    rw [← e] at s
    have j := u.erase c e
    have w := Derivable.extendContext c j s
    exact .piLam j (v.erase w (by simp [Context.withTerm, e]))
      (i w (by simp [Context.withTerm, e]) x)
  | app _ _ _ _ _ _ i j =>
    subst Ξ
    exact .piApp (i c e rfl) (j c e rfl)
  | pair u v _ _ _ _ i j =>
    subst Ξ
    have s := u.scope ctx.cubes
    rw [← e] at s
    have h := u.erase c e
    have w := Derivable.extendContext c h s
    exact .sigmaPair h (v.erase w (by simp [Context.withTerm, e])) (i c e rfl) (j c e rfl)
  | fst _ _ _ _ i => exact .sigmaFst (i c e x)
  | snd _ _ _ _ _ i =>
    subst Ξ
    exact .sigmaSnd (i c e rfl)

structure Computes (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) (Γ : TyCtx) (G : Tel μ) (a A : Expr) (z : Entry μ G.1) : Prop where
  type : evaluate H hμ Γ G A = some z.1
  term : run H hμ hints Γ G a = some z

theorem Computes.denotes {z : Entry μ G.1}
    (c : Computes H hμ hints ctx.types G a A z) :
    (model H hμ hints base).TermDenotes ctx G z.1 a z.2 := by
  have h : (model H hμ hints base).interpOtherTerm ctx G z.1 a = some z.2 := by
    change (match run H hμ hints ctx.types G a with
      | some b => check z.1 b
      | none => (Formation.model H hμ base).interpOtherTerm ctx G z.1 a) = some z.2
    rw [c.term]
    exact check_ok z.2
  cases a <;> try exact h
  case var i =>
    exact reads_var ctx (I := model H hμ hints base) (i := i) c.term rfl

theorem Computes.atType {z : Entry μ G.1}
    (c : Computes H hμ hints Γ G a A z) {X : RealizedTable μ μ G.1}
    (e : evaluate H hμ Γ G A = some X) :
    ∃ v : Section (ordinalSplit μ) X, run H hμ hints Γ G a = some ⟨X, v⟩ := by
  have eq := Option.some.inj (c.type.symm.trans e)
  subst X
  exact ⟨z.2, c.term⟩

theorem run_lam {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    {v : Section (ordinalSplit μ) Y} (x : evaluate H hμ Γ G A = some X)
    (e : run H hμ hints ((.id, A) :: Γ) (push G X) b = some ⟨Y, v⟩) :
    run H hμ hints Γ G (.lam A b) = some ⟨(prodOp hμ).form X Y, (prodOp hμ).intro v⟩ := by
  simp only [run, x, e, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem run_app {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    {u : Section (ordinalSplit μ) ((prodOp hμ).form X Y)} {v : Section (ordinalSplit μ) X}
    (h : binder H hμ hints Γ G (.app f a) = some ⟨X, Y⟩)
    (r : run H hμ hints Γ G f = some ⟨_, u⟩) (e : run H hμ hints Γ G a = some ⟨X, v⟩) :
    run H hμ hints Γ G (.app f a) = some ⟨Y.reindex v.val, (prodOp hμ).apply u v⟩ := by
  simp only [run, h, r, e, Option.bind_eq_bind, Option.bind_some]
  erw [check_ok u, Option.bind_some, check_ok v, Option.bind_some]
  rfl

theorem run_pair {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    {v : Section (ordinalSplit μ) X} {w : Section (ordinalSplit μ) (Y.reindex v.val)}
    (h : binder H hμ hints Γ G (.pair a b) = some ⟨X, Y⟩)
    (r : run H hμ hints Γ G a = some ⟨X, v⟩) (e : run H hμ hints Γ G b = some ⟨_, w⟩) :
    run H hμ hints Γ G (.pair a b) = some ⟨(sumOp hμ).form X Y, (sumOp hμ).pair ⟨v, w⟩⟩ := by
  simp only [run, h, r, e, Option.bind_eq_bind, Option.bind_some]
  erw [check_ok v, Option.bind_some, check_ok w, Option.bind_some]
  rfl

theorem run_fst {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    {v : Section (ordinalSplit μ) ((sumOp hμ).form X Y)}
    (h : binder H hμ hints Γ G (.fst p) = some ⟨X, Y⟩)
    (e : run H hμ hints Γ G p = some ⟨_, v⟩) :
    run H hμ hints Γ G (.fst p) = some ⟨X, (sumOp hμ).fst v⟩ := by
  simp only [run, h, e, Option.bind_eq_bind, Option.bind_some]
  erw [check_ok v, Option.bind_some]
  rfl

theorem run_snd {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    {v : Section (ordinalSplit μ) ((sumOp hμ).form X Y)}
    (h : binder H hμ hints Γ G (.snd p) = some ⟨X, Y⟩)
    (e : run H hμ hints Γ G p = some ⟨_, v⟩) :
    run H hμ hints Γ G (.snd p) =
      some ⟨Y.reindex ((sumOp hμ).fst v).val, (sumOp hμ).snd v⟩ := by
  simp only [run, h, e, Option.bind_eq_bind, Option.bind_some]
  erw [check_ok v, Option.bind_some]
  rfl

theorem pi_eval {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (x : evaluate H hμ Γ G A = some X)
    (y : evaluate H hμ ((.id, A) :: Γ) (push G X) B = some Y) :
    evaluate H hμ Γ G (.pi A B) = some ((prodOp hμ).form X Y) := by
  rw [evaluate, x, Option.bind_some, y, Option.map_some]
  rfl

theorem sigma_eval {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (x : evaluate H hμ Γ G A = some X)
    (y : evaluate H hμ ((.id, A) :: Γ) (push G X) B = some Y) :
    evaluate H hμ Γ G (.sigma A B) = some ((sumOp hμ).form X Y) := by
  rw [evaluate, x, Option.bind_some, y, Option.map_some]
  rfl

theorem Typing.compute (d : Typing H hints Ξ Γ a A)
    (s : Slots L H Γ G) (vars : Declarations H hμ Γ G) :
    ∃ z, Computes H hμ hints Γ G a A z := by
  induction d generalizing G with
  | var e =>
    obtain ⟨_, v, _, t, w⟩ := vars e
    exact ⟨v, t, w⟩
  | lam u w _ i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    have next : Slots L H _ _ := extend_slots s x
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) next
    obtain ⟨_, c⟩ := i next (vars.extend s u x)
    obtain ⟨v, e⟩ := c.atType y
    exact ⟨_, pi_eval x y, run_lam x e⟩
  | app u w _ _ h key i j =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, c⟩ := i s vars
    obtain ⟨_, e⟩ := c.atType (pi_eval x y)
    obtain ⟨_, d⟩ := j s vars
    obtain ⟨v, r⟩ := d.atType x
    have m := instantiate s x v h (by intro k eq; rw [eq] at r; exact r)
    exact ⟨_, w.natural m y, run_app (binding key x y) e r⟩
  | pair u w _ _ h key i j =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, c⟩ := i s vars
    obtain ⟨v, e⟩ := c.atType x
    have m := instantiate s x v h (by intro k eq; rw [eq] at e; exact e)
    obtain ⟨_, d⟩ := j s vars
    obtain ⟨_, r⟩ := d.atType (w.natural m y)
    exact ⟨_, sigma_eval x y, run_pair (binding key x y) e r⟩
  | fst u w _ key i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, c⟩ := i s vars
    obtain ⟨_, e⟩ := c.atType (sigma_eval x y)
    exact ⟨_, x, run_fst (binding key x y) e⟩
  | snd u w _ h key i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots s x)
    obtain ⟨_, c⟩ := i s vars
    obtain ⟨v, e⟩ := c.atType (sigma_eval x y)
    have m := instantiate s x ((sumOp hμ).fst v) h (by intro k eq; cases eq)
    exact ⟨_, w.natural m y, run_snd (binding key x y) e⟩

theorem Computes.valid {z : Entry μ G.1} (c : Computes H hμ hints ctx.types G a A z)
    (ready : (Formation.model H hμ base).ContextReady ctx G) :
    (model H hμ hints base).Valid (.hasType ctx a A) :=
  ⟨G, ready, _, c.type, z.2, c.denotes⟩

theorem Typing.sound (d : Typing H hints ctx.cubes ctx.types a A)
    (c : Telescope H ctx.types) (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true) :
    Derivable L (.hasType ctx a A) ∧ (model H hμ hints base).Valid (.hasType ctx a A) := by
  obtain ⟨G, ready, s, vars⟩ := c.ready (hμ := hμ) (base := base) faces
  obtain ⟨_, e⟩ := d.compute s vars
  exact ⟨d.erase ready.2.1 rfl rfl, e.valid ready⟩

variable {σ : F.1 ⟶ G.1}

private abbrev P := ordinalComprehension μ

private theorem same (m : Moves H Γ Γ G F Expr.var σ)
    {X : RealizedTable μ μ G.1} (u : Form H Γ A l)
    (e : evaluate H hμ Γ G A = some X) :
    evaluate H hμ Γ F A = some (X.reindex σ) := by
  have a := u.natural (Ξ := []) m e
  rw [Expr.substTerm_id] at a
  exact a

theorem pull_lam {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (v : Section (ordinalSplit μ) Y) :
    pull σ (μ := μ) ⟨(prodOp hμ).form X Y, (prodOp hμ).intro v⟩ =
      ⟨(prodOp hμ).form (X.reindex σ) (Y.reindex (P.square σ X).map),
        (prodOp hμ).intro (P.reindex (P.square σ X).map v)⟩ :=
  pack _ ((prodOp hμ).intro_reindex σ v)

theorem pull_pair {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (v : Section (ordinalSplit μ) X)
    (w : Section (ordinalSplit μ) (Y.reindex v.val)) :
    pull σ (μ := μ) ⟨(sumOp hμ).form X Y, (sumOp hμ).pair ⟨v, w⟩⟩ =
      ⟨(sumOp hμ).form (X.reindex σ) (Y.reindex (P.square σ X).map),
        (sumOp hμ).pair ⟨P.reindex σ v, (P.reindex σ w).transport (P.instantiate_reindex σ Y v)⟩⟩ :=
  pack _ ((sumOp hμ).pair_reindex σ ⟨v, w⟩)

theorem pull_app {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (u : Section (ordinalSplit μ) ((prodOp hμ).form X Y))
    (v : Section (ordinalSplit μ) X) :
    pull σ (μ := μ) ⟨Y.reindex v.val, (prodOp hμ).apply u v⟩ =
      ⟨(Y.reindex (P.square σ X).map).reindex (P.reindex σ v).val,
        (prodOp hμ).apply ((P.reindex σ u).transport ((prodOp hμ).form_reindex σ X Y))
          (P.reindex σ v)⟩ :=
  pack _ ((prodOp hμ).apply_reindex σ u v)

theorem pull_fst {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (v : Section (ordinalSplit μ) ((sumOp hμ).form X Y)) :
    pull σ (μ := μ) ⟨X, (sumOp hμ).fst v⟩ =
      ⟨X.reindex σ, (sumOp hμ).fst ((P.reindex σ v).transport ((sumOp hμ).form_reindex σ X Y))⟩ :=
  pack rfl ((sumOp hμ).fst_reindex σ v).symm

theorem pull_snd {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (v : Section (ordinalSplit μ) ((sumOp hμ).form X Y)) :
    let z := (P.reindex σ v).transport ((sumOp hμ).form_reindex σ X Y)
    pull σ (μ := μ) ⟨Y.reindex ((sumOp hμ).fst v).val, (sumOp hμ).snd v⟩ =
      ⟨(Y.reindex (P.square σ X).map).reindex ((sumOp hμ).fst z).val, (sumOp hμ).snd z⟩ := by
  let z := (P.reindex σ v).transport ((sumOp hμ).form_reindex σ X Y)
  have e := (sumOp hμ).snd_reindex σ v
  exact (pack _ e.symm).trans (pack (a := (sumOp hμ).snd z)
    (congrArg (fun a : Section (ordinalSplit μ) (X.reindex σ) =>
      (Y.reindex (P.square σ X).map).reindex a.val) ((sumOp hμ).fst_reindex σ v)) rfl).symm

private theorem func_input {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (u : Section (ordinalSplit μ) ((prodOp hμ).form X Y)) :
    pull σ (μ := μ) ⟨_, u⟩ =
      ⟨(prodOp hμ).form (X.reindex σ) (Y.reindex (P.square σ X).map),
        (P.reindex σ u).transport ((prodOp hμ).form_reindex σ X Y)⟩ :=
  pack _ rfl

private theorem sum_input {X : RealizedTable μ μ G.1} {Y : RealizedTable μ μ X.display.total}
    (σ : F.1 ⟶ G.1) (u : Section (ordinalSplit μ) ((sumOp hμ).form X Y)) :
    pull σ (μ := μ) ⟨_, u⟩ =
      ⟨(sumOp hμ).form (X.reindex σ) (Y.reindex (P.square σ X).map),
        (P.reindex σ u).transport ((sumOp hμ).form_reindex σ X Y)⟩ :=
  pack _ rfl

private theorem align {D : BisimplicialSet.{u}} {X Y : RealizedTable μ μ D}
    (a : Section (ordinalSplit μ) X) (e : X = Y) :
    (⟨X, a⟩ : Entry μ D) = ⟨Y, a.transport e⟩ := pack e rfl

private theorem fix_zero (r : Renames G F id σ) (X : RealizedTable μ μ G.1) :
    Renames (push G X) (push F (X.reindex σ)) id (P.square σ X).map := by
  have e : TermRenaming.lift id = id := by funext i; cases i <;> rfl
  exact e ▸ r.lift X

/-- Evaluate the very same raw term in a second telescope over a
generalized test. Both the table and the section must agree. -/
theorem Typing.natural (d : Typing H hints Ξ Γ a A)
    (vars : Declarations H hμ Γ G)
    (m : Moves H Γ Γ G F Expr.var σ) (ρ : Renames G F id σ)
    {z : Entry μ G.1} (e : run H hμ hints Γ G a = some z) :
    run H hμ hints Γ F a = some (pull σ z) := by
  induction d generalizing G F z with
  | var _ => exact ρ e
  | lam u w d i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    have s : Slots L H _ _ := extend_slots m.src x
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) s
    have next := vars.extend m.src u x
    obtain ⟨_, c⟩ := d.compute s next
    obtain ⟨v, b⟩ := c.atType y
    have eq := Option.some.inj (e.symm.trans (run_lam x b))
    subst z
    have arg := i next (m.lift_id u x) (fix_zero ρ X) b
    exact (run_lam (same m u x) arg).trans
      (congrArg some (pull_lam (hμ := hμ) (G := G) (F := F) (X := X) (Y := Y) σ v).symm)
  | app u w df da h key i j =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, cf⟩ := df.compute m.src vars
    obtain ⟨g, f⟩ := cf.atType (pi_eval x y)
    obtain ⟨_, ca⟩ := da.compute m.src vars
    obtain ⟨v, a⟩ := ca.atType x
    have eq := Option.some.inj (e.symm.trans (run_app (binding key x y) f a))
    subst z
    have r := i vars m ρ f
    have arg := j vars m ρ a
    have k := binding key (same m u x) (same (m.lift_id u x) w y)
    have rf := r.trans (congrArg some (func_input (G := G) (F := F) (X := X) (Y := Y)
      (hμ := hμ) σ g))
    exact (run_app k rf arg).trans (congrArg some
      (pull_app (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ g v).symm)

  | pair u w da db h key i j =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, ca⟩ := da.compute m.src vars
    obtain ⟨v, a⟩ := ca.atType x
    have n := instantiate m.src x v h (by intro k eq; rw [eq] at a; exact a)
    obtain ⟨_, cb⟩ := db.compute m.src vars
    obtain ⟨q, b⟩ := cb.atType (w.natural n y)
    have eq := Option.some.inj (e.symm.trans (run_pair (binding key x y) a b))
    subst z
    have av := i vars m ρ a
    have bv := j vars m ρ b
    have k := binding key (same m u x) (same (m.lift_id u x) w y)
    have aq := bv.trans (congrArg some (align (P.reindex σ q) (P.instantiate_reindex σ Y v)))
    exact (run_pair k av aq).trans (congrArg some
      (pull_pair (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v q).symm)
  | fst u w dp key i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, cp⟩ := dp.compute m.src vars
    obtain ⟨v, p⟩ := cp.atType (sigma_eval x y)
    have eq := Option.some.inj (e.symm.trans (run_fst (binding key x y) p))
    subst z
    have k := binding key (same m u x) (same (m.lift_id u x) w y)
    have pv := (i vars m ρ p).trans (congrArg some
      (sum_input (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v))
    exact (run_fst k pv).trans (congrArg some
      (pull_fst (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v).symm)
  | snd u w dp _ key i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, cp⟩ := dp.compute m.src vars
    obtain ⟨v, p⟩ := cp.atType (sigma_eval x y)
    have eq := Option.some.inj (e.symm.trans (run_snd (binding key x y) p))
    subst z
    have k := binding key (same m u x) (same (m.lift_id u x) w y)
    have pv := (i vars m ρ p).trans (congrArg some
      (sum_input (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v))
    exact (run_snd k pv).trans (congrArg some
      (pull_snd (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v).symm)

/-- For every map into the chosen horizontal base the evaluated term
at the changed telescope computes the pulled-back section. -/
theorem Typing.tests (d : Typing H hints Ξ Γ a A) (c : Telescope H Γ)
    {C D : BisimplicialSet.{u}} (f : D ⟶ C) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ C) (q : F.1 ⟶ D),
      telescope H hμ C Γ = some G ∧ telescope H hμ D Γ = some F ∧
      Projects C G p ∧ Projects D F q ∧ σ ≫ p = q ≫ f ∧
      ∃ v, Computes H hμ hints Γ G a A v ∧
        Computes H hμ hints Γ F a A (pull σ v) := by
  obtain ⟨G, F, σ, p, q, e, e', u, w, h, r, m⟩ := c.change (hμ := hμ) f
  obtain ⟨G', eg, _, _, vars⟩ := c.compute (hμ := hμ) C
  have eq := Option.some.inj (eg.symm.trans e)
  subst G'
  obtain ⟨F', ef, _, _, vars'⟩ := c.compute (hμ := hμ) D
  have eq := Option.some.inj (ef.symm.trans e')
  subst F'
  obtain ⟨v, cv⟩ := d.compute m.src vars
  obtain ⟨v', cv'⟩ := d.compute m.dst vars'
  have ev := d.natural vars m r cv.term
  have eq := Option.some.inj (cv'.term.symm.trans ev)
  subst v'
  exact ⟨G, F, σ, p, q, e, e', u, w, h, v, cv, cv'⟩

private theorem code_agrees (d : Form H Γ A l) {X : RealizedTable μ μ G.1}
    {v : Section (ordinalSplit μ) X} (ht : ctx.types = Γ)
    (den : (Formation.model H hμ base).TermDenotes ctx G X A v) :
    (model H hμ hints base).TermDenotes ctx G X A v := by
  induction d with
  | basic p =>
    obtain ⟨_, t, _⟩ := p
    cases t <;> exact den
  | up _ _ _ i => exact i ht den
  | pi | sigma => exact den

theorem formation (d : Form H ctx.types A l)
    (c : Telescope H ctx.types) (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true) :
    (model H hμ hints base).Valid (.isType ctx A l) ∧
    (model H hμ hints base).Valid (.hasType ctx A (.univ l)) := by
  obtain ⟨⟨_, t⟩, _, G, ok, X, e, v, den⟩ := d.sound (hμ := hμ) (base := base) c faces
  exact ⟨t, G, ok, X, e, v, code_agrees d rfl den⟩

end
end RzkBridge.Direct.Terms
