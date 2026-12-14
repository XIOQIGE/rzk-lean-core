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

variable {keys : Hints}

def labels (hints keys : Hints) (Ξ : CubeCtx) (Γ Δ : TyCtx) (t : TermSubst) (e : Expr) : Prop :=
  ∀ ⦃A B : Expr⦄, hints Γ e = some (A, B) →
    keys Δ (e.substTerm Ξ t) = some (A.substTerm Ξ t, B.substTerm Ξ t.lift)

/-- Hint coherence is a syntactic condition on just the nodes used. -/
def Aligned (hints keys : Hints) (Ξ : CubeCtx) (Γ Δ : TyCtx) (t : TermSubst) : Expr → Prop
  | .lam A b => Aligned hints keys Ξ ((.id, A) :: Γ) ((.id, A.substTerm Ξ t) :: Δ) t.lift b
  | .app f a => labels hints keys Ξ Γ Δ t (.app f a) ∧
      Aligned hints keys Ξ Γ Δ t f ∧ Aligned hints keys Ξ Γ Δ t a
  | .pair a b => labels hints keys Ξ Γ Δ t (.pair a b) ∧
      Aligned hints keys Ξ Γ Δ t a ∧ Aligned hints keys Ξ Γ Δ t b
  | .fst p => labels hints keys Ξ Γ Δ t (.fst p) ∧ Aligned hints keys Ξ Γ Δ t p
  | .snd p => labels hints keys Ξ Γ Δ t (.snd p) ∧ Aligned hints keys Ξ Γ Δ t p
  | _ => True

/-- Only ordinary code annotations are queried by the formation algorithm. -/
def MapsCodes (Γ Δ : TyCtx) (ρ : TermRenaming) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃l : Level⦄, Γ[i]? = some (.id, .univ l) → Δ[ρ i]? = some (.id, .univ l)

theorem MapsCodes.comp {Θ : TyCtx} {ρ η : TermRenaming} (r : MapsCodes Γ Δ ρ)
    (s : MapsCodes Δ Θ η) : MapsCodes Γ Θ (η ∘ ρ) := by
  intro i l e
  exact s (r e)

/-- Each replacement computes the pulled entry in every further
compatible renaming. Only the original slots are tested here. -/
def Images (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible) (keys : Hints)
    (G F : Tel μ) (Δ : TyCtx) (t : TermSubst) (σ : F.1 ⟶ G.1) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃z : Entry μ G.1⦄, slot G i = some z →
    ∀ ⦃W : Tel μ⦄ ⦃Θ : TyCtx⦄ ⦃ρ : TermRenaming⦄ ⦃τ : W.1 ⟶ F.1⦄,
      Slots L H Θ W → Renames F W ρ τ → MapsCodes Δ Θ ρ →
        run H hμ keys Θ W ((t i).renameTerm ρ) = some (pull τ (pull σ z))

variable {ρ : TermRenaming} {t : TermSubst}

theorem Images.renaming (r : Renames G F ρ σ) :
    Images H hμ keys G F Δ (fun i => .var (ρ i)) σ := by
  intro i z e W Θ η τ _ s _
  exact s (r e)

theorem Images.here (u : Images H hμ keys G F Δ t σ) (s : Slots L H Δ F)
    {i : ℕ} {z : Entry μ G.1} (e : slot G i = some z) :
    run H hμ keys Δ F (t i) = some (pull σ z) := by
  have q := u e s (Renames.refl F) (by intro i l h; exact h)
  have rid (a : Expr) : a.renameTerm id = a := by
    have h : TermRenaming.lift id = id := by funext i; cases i <;> rfl
    induction a <;> simp [Expr.renameTerm, *]
  rw [rid, pull_id] at q
  exact q

theorem Images.lift (u : Images H hμ keys G F Δ t σ)
    (X : RealizedTable μ μ G.1) (A : Expr) :
    Images H hμ keys (push G X) (push F (X.reindex σ)) ((.id, A) :: Δ) t.lift
      (P.square σ X).map := by
  intro i b e W Θ η τ slots r codes
  cases i with
  | zero =>
    have eq : top X = b := Option.some.inj e
    erw [← eq, top_square]
    exact r (i := 0) (b := top (X.reindex σ)) rfl
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨z, hit, rfl⟩ := e
    have eq : pull (P.square σ X).map (pull X.display.proj z) =
        pull (X.reindex σ).display.proj (pull σ z) := by
      erw [← pull_comp, ← pull_comp]
      exact congrArg (fun f => pull f z) (P.square σ X).commutes
    have ann : MapsCodes Δ ((.id, A) :: Δ) Nat.succ := by intro i l h; exact h
    have k := u hit slots ((Renames.drop F (X.reindex σ)).comp r) (ann.comp codes)
    erw [TermSubst.lift, Expr.renameTerm_comp, eq, ← pull_comp]
    exact k

/-- Re-evaluating a substituted term recovers the pullback of its full
entry. Code variables use `Moves` in families, ordinary term occurrences
use `Images`, and the two hint functions agree along the substitution. -/
theorem Typing.action (d : Typing H hints Ξ Γ a A)
    (vars : Declarations H hμ Γ G)
    (m : Moves H Γ Δ G F t σ) (ρ : Images H hμ keys G F Δ t σ)
    (compat : Aligned hints keys Ξ Γ Δ t a)
    {z : Entry μ G.1} (e : run H hμ hints Γ G a = some z) :
    run H hμ keys Δ F (a.substTerm Ξ t) = some (pull σ z) := by
  induction d generalizing Δ t G F z with
  | var _ => exact ρ.here m.dst e
  | lam u w d i =>
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    have s : Slots L H _ _ := extend_slots m.src x
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) s
    have next := vars.extend m.src u x
    obtain ⟨_, c⟩ := d.compute s next
    obtain ⟨v, b⟩ := c.atType y
    have eq := Option.some.inj (e.symm.trans (run_lam x b))
    subst z
    have wx := u.natural (Ξ := Ξ) m x
    rw [Aligned] at compat
    have arg := i next (m.lift u x wx) (ρ.lift X _) compat b
    rw [Expr.substTerm]
    exact (run_lam wx arg).trans
      (congrArg some (pull_lam (hμ := hμ) (G := G) (F := F) (X := X) (Y := Y) σ v).symm)
  | app u w df da h key i j =>
    rw [Aligned] at compat
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, cf⟩ := df.compute m.src vars
    obtain ⟨g, f⟩ := cf.atType (pi_eval x y)
    obtain ⟨_, ca⟩ := da.compute m.src vars
    obtain ⟨v, a⟩ := ca.atType x
    have eq := Option.some.inj (e.symm.trans (run_app (binding key x y) f a))
    subst z
    have r := i vars m ρ compat.2.1 f
    have arg := j vars m ρ compat.2.2 a
    have wx := u.natural (Ξ := Ξ) m x
    have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
    have k := binding (compat.1 key) wx wy
    rw [Expr.substTerm] at k ⊢
    have rf := r.trans (congrArg some (func_input (G := G) (F := F) (X := X) (Y := Y)
      (hμ := hμ) σ g))
    exact (run_app k rf arg).trans (congrArg some
      (pull_app (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ g v).symm)
  | pair u w da db h key i j =>
    rw [Aligned] at compat
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, ca⟩ := da.compute m.src vars
    obtain ⟨v, a⟩ := ca.atType x
    have n := instantiate m.src x v h (by intro k eq; rw [eq] at a; exact a)
    obtain ⟨_, cb⟩ := db.compute m.src vars
    obtain ⟨q, b⟩ := cb.atType (w.natural n y)
    have eq := Option.some.inj (e.symm.trans (run_pair (binding key x y) a b))
    subst z
    have av := i vars m ρ compat.2.1 a
    have bv := j vars m ρ compat.2.2 b
    have wx := u.natural (Ξ := Ξ) m x
    have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
    have k := binding (compat.1 key) wx wy
    rw [Expr.substTerm] at k ⊢
    have aq := bv.trans (congrArg some (align (P.reindex σ q) (P.instantiate_reindex σ Y v)))
    exact (run_pair k av aq).trans (congrArg some
      (pull_pair (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v q).symm)
  | fst u w dp key i =>
    rw [Aligned] at compat
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, cp⟩ := dp.compute m.src vars
    obtain ⟨v, p⟩ := cp.atType (sigma_eval x y)
    have eq := Option.some.inj (e.symm.trans (run_fst (binding key x y) p))
    subst z
    have wx := u.natural (Ξ := Ξ) m x
    have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
    have k := binding (compat.1 key) wx wy
    rw [Expr.substTerm] at k ⊢
    have pv := (i vars m ρ compat.2 p).trans (congrArg some
      (sum_input (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v))
    exact (run_fst k pv).trans (congrArg some
      (pull_fst (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v).symm)
  | snd u w dp _ key i =>
    rw [Aligned] at compat
    obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) m.src
    obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) (extend_slots m.src x)
    obtain ⟨_, cp⟩ := dp.compute m.src vars
    obtain ⟨v, p⟩ := cp.atType (sigma_eval x y)
    have eq := Option.some.inj (e.symm.trans (run_snd (binding key x y) p))
    subst z
    have wx := u.natural (Ξ := Ξ) m x
    have wy := w.natural (Ξ := Ξ) (m.lift u x wx) y
    have k := binding (compat.1 key) wx wy
    rw [Expr.substTerm] at k ⊢
    have pv := (i vars m ρ compat.2 p).trans (congrArg some
      (sum_input (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v))
    exact (run_snd k pv).trans (congrArg some
      (pull_snd (G := G) (F := F) (X := X) (Y := Y) (hμ := hμ) σ v).symm)

private theorem liftId : TermSubst.lift Expr.var = Expr.var := by funext i; cases i <;> rfl

private theorem labels_id (hints : Hints) (Γ : TyCtx) (Ξ : CubeCtx) (a : Expr) :
    labels hints hints Ξ Γ Γ Expr.var a := by
  intro A B e
  rw [liftId, Expr.substTerm_id, Expr.substTerm_id, Expr.substTerm_id]
  exact e

theorem Aligned.refl (hints : Hints) (Γ : TyCtx) (Ξ : CubeCtx) (a : Expr) :
    Aligned hints hints Ξ Γ Γ Expr.var a := by
  induction a generalizing Γ <;> simp only [Aligned, labels_id, liftId, Expr.substTerm_id, *,
    and_self]

private theorem asSubst (a : Expr) (Ξ : CubeCtx) (ρ : TermRenaming) :
    a.substTerm Ξ (fun i => .var (ρ i)) = a.renameTerm ρ := by
  rw [← Expr.substTerm_id (a.renameTerm ρ) Ξ, Expr.substTerm_renameTerm]

theorem Typing.rename (d : Typing H hints Ξ Γ a A)
    (vars : Declarations H hμ Γ G) (src : Slots L H Γ G) (dst : Slots L H Δ F)
    (r : Renames G F ρ σ) (ann : MapsCodes Γ Δ ρ)
    (compat : Aligned hints keys Ξ Γ Δ (fun i => .var (ρ i)) a)
    {z : Entry μ G.1} (e : run H hμ hints Γ G a = some z) :
    run H hμ keys Δ F (a.renameTerm ρ) = some (pull σ z) := by
  rw [← asSubst a Ξ]
  exact d.action vars (Moves.renaming r src dst ann) (Images.renaming r) compat e

/-- Hints for an inserted subterm must still identify its original
binders after weakening. This imposes no condition on denotations. -/
def Portable (hints keys : Hints) (Ξ : CubeCtx) (Γ : TyCtx) (a : Expr) : Prop :=
  ∀ ⦃Δ : TyCtx⦄ ⦃ρ : TermRenaming⦄, MapsCodes Γ Δ ρ →
    Aligned hints keys Ξ Γ Δ (fun i => .var (ρ i)) a

theorem Images.single (d : Typing H hints Ξ Γ a A)
    (vars : Declarations H hμ Γ G) (s : Slots L H Γ G)
    (coh : Portable hints keys Ξ Γ a)
    {X : RealizedTable μ μ G.1} {v : Section (ordinalSplit μ) X}
    (ev : run H hμ hints Γ G a = some ⟨X, v⟩) :
    Images H hμ keys (push G X) G Γ (.single a) v.val := by
  intro i c e W Θ η τ dst r ann
  cases i with
  | zero =>
    have hc : top X = c := Option.some.inj e
    erw [← hc, top_section]
    exact d.rename vars s dst r ann (coh ann) ev
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨b, hb, rfl⟩ := e
    have eq : pull v.val (pull X.display.proj b) = b := by
      erw [← pull_comp]
      exact (congrArg (fun f => pull f b) v.property).trans (pull_id b)
    erw [eq]
    exact r hb

/-- Evaluate the very same raw term in a second telescope over a
generalized test. Both the table and the section must agree. -/
theorem Typing.natural (d : Typing H hints Ξ Γ a A)
    (vars : Declarations H hμ Γ G)
    (m : Moves H Γ Γ G F Expr.var σ) (ρ : Renames G F id σ)
    {z : Entry μ G.1} (e : run H hμ hints Γ G a = some z) :
    run H hμ hints Γ F a = some (pull σ z) := by
  have k := d.action vars m (Images.renaming ρ) (Aligned.refl hints Γ Ξ a) e
  rw [Expr.substTerm_id] at k
  exact k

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

theorem conversion (ok : (Formation.model H hμ base).ContextReady ctx G)
    {X : RealizedTable μ μ G.1} {v : Section (ordinalSplit μ) X}
    (x : evaluate H hμ ctx.types G A = some X)
    (r : run H hμ hints ctx.types G a = some ⟨X, v⟩)
    (s : run H hμ hints ctx.types G b = some ⟨X, v⟩) :
    (model H hμ hints base).Valid (.convTerm ctx a b A) := by
  have ca : Computes H hμ hints ctx.types G a A ⟨X, v⟩ := ⟨x, r⟩
  have cb : Computes H hμ hints ctx.types G b A ⟨X, v⟩ := ⟨x, s⟩
  exact ⟨G, ok, X, x, v, ca.denotes, cb.denotes⟩

/-- Ordinary β, including interpretation of the raw contractum. The
single-substitution image condition follows from the argument typing and
syntactic portability. The level and code restrictions of formation remain. -/
theorem piBeta (tel : Telescope H ctx.types)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (u : Form H ctx.types A l) (w : Form H ((.id, A) :: ctx.types) B k)
    (db : Typing H hints ctx.cubes ((.id, A) :: ctx.types) b B)
    (da : Typing H hints ctx.cubes ctx.types a A)
    (scope : a.checkScope ctx.cubes ctx.types.length = true)
    (adm : Admissible ctx.types A a)
    (key : hints ctx.types (.app (.lam A b) a) = some (A, B))
    (coh : Portable hints hints ctx.cubes ctx.types a)
    (aligned : Aligned hints hints ctx.cubes ((.id, A) :: ctx.types) ctx.types (.single a) b) :
    let j := Judgment.convTerm ctx (.app (.lam A b) a)
      (b.substTerm ctx.cubes (.single a)) (B.substTerm ctx.cubes (.single a))
    Derivable L j ∧ (model H hμ hints base).Valid j := by
  obtain ⟨G, ok, s, vars⟩ := tel.ready (hμ := hμ) (base := base) faces
  have aTy := u.erase ok.2.1 rfl
  have c : CheckedContext L (ctx.withTerm A) := .extendContext ok.2.1 aTy (u.scope _)
  refine ⟨.piBeta aTy (w.erase c rfl) (db.erase c rfl rfl) (da.erase ok.2.1 rfl rfl) scope, ?_⟩
  obtain ⟨_, X, x, _⟩ := u.compute (hμ := hμ) s
  have ext : Slots L H _ _ := extend_slots s x
  obtain ⟨_, Y, y, _⟩ := w.compute (hμ := hμ) ext
  have next := vars.extend s u x
  obtain ⟨_, cb⟩ := db.compute ext next
  obtain ⟨d, eb⟩ := cb.atType y
  obtain ⟨_, ca⟩ := da.compute s vars
  obtain ⟨v, ea⟩ := ca.atType x
  have m := instantiate s x v adm (by intro i eq; rw [eq] at ea; exact ea)
  have beta := run_app (binding key x y) (run_lam x eb) ea
  have law := (ordinalDependentProducts hμ).beta d v
  erw [law] at beta
  exact conversion ok (w.natural m y) beta
    (db.action next m (Images.single da vars s coh ea) aligned eb)

end
end RzkBridge.Direct.Terms
