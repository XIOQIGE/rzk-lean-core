import RzkCore.C1.Judgment

/-!
# Ordered C1 guard patterns

C2a, "Extension labels", §5 of Phase III 02-metatheory/conversion.md,
specification 8c97f8ab716bc372, reading d63a8dfb6a436b5d542b22ddfd3334722b48b9c6.

The last `r` coordinates are fresh. Their indices and all constructors above
them are rigid. Old-only subexpressions compare under the base guard,
not the domain or a patch. The positive formula tree stays ordered.

* `list_iff`: the Boolean test is equivalent to factoring an entire ordered
  list through a single template list and two agreeing base tuples.
* `checks_eval` and `checks_both`: soundness on weak chains and stability
  under compatible substitutions (including two distinct substitutions).

This is only the formula part of the comparison. No judgmental equality of
types or terms, inversion rule or change to the verifier is asserted.
-/

namespace RzkCore.C1.GuardPattern

open Judgment

variable {k r l m n : Nat}

def Agree (γ : Tope k) (σ τ : ShapeTuple k l) : Prop :=
  ∀ i, ShapeEqual γ (σ i) (τ i)

/-- Each old-only subtree is compared in the *unextended* base. -/
inductive ExprMatch (γ : Tope k) (r : Nat) :
    IntervalExpr (k + r) → IntervalExpr (k + r) → Prop where
  | old (a b : IntervalExpr k) (h : ShapeEqual γ a b) :
      ExprMatch γ r (a.subst (ShapeTuple.weaken k r)) (b.subst (ShapeTuple.weaken k r))
  | fresh (i : Fin r) : ExprMatch γ r (.coord (i.natAdd k)) (.coord (i.natAdd k))
  | meet {a b c d} : ExprMatch γ r a c → ExprMatch γ r b d → ExprMatch γ r (.meet a b) (.meet c d)
  | join {a b c d} : ExprMatch γ r a c → ExprMatch γ r b d → ExprMatch γ r (.join a b) (.join c d)

/-- Positive connectives and the two sides of each inequality retain their order. -/
inductive FormulaMatch (γ : Tope k) (r : Nat) : Tope (k + r) → Tope (k + r) → Prop where
  | top : FormulaMatch γ r .top .top
  | bot : FormulaMatch γ r .bot .bot
  | le {a b c d} : ExprMatch γ r a c → ExprMatch γ r b d → FormulaMatch γ r (.le a b) (.le c d)
  | and {a b c d} : FormulaMatch γ r a c → FormulaMatch γ r b d →
      FormulaMatch γ r (.and a b) (.and c d)
  | or {a b c d} : FormulaMatch γ r a c → FormulaMatch γ r b d →
      FormulaMatch γ r (.or a b) (.or c d)

private theorem same {γ : Tope k} (e : IntervalExpr k) : ShapeEqual γ e e := by
  have h : γ.Entails (.le e e) :=
    fun _ _ _ => (Tope.eval_le_eq_true_iff ..).2 (fun _ => Bool.le_refl _)
  exact ⟨h, h⟩

private theorem same_eval {γ : Tope k} {a b : IntervalExpr k} (h : ShapeEqual γ a b)
    {c : Chain k n} (hc : γ.eval c = true) (i : Fin (n + 1)) :
    a.eval (c.vertex i) = b.eval (c.vertex i) :=
  Bool.le_antisymm ((Tope.eval_le_eq_true_iff ..).1 (h.1 _ c hc) i)
    ((Tope.eval_le_eq_true_iff ..).1 (h.2 _ c hc) i)

theorem ExprMatch.eval {γ : Tope k} {a b : IntervalExpr (k + r)} (h : ExprMatch γ r a b)
    {c : Chain (k + r) n} (hc : γ.eval (c.map (ShapeTuple.weaken k r)) = true)
    (i : Fin (n + 1)) : a.eval (c.vertex i) = b.eval (c.vertex i) := by
  induction h with
  | old a b h =>
    rw [IntervalExpr.eval_subst, IntervalExpr.eval_subst]
    exact same_eval h hc i
  | fresh => rfl
  | meet _ _ ih jh | join _ _ ih jh => simp only [IntervalExpr.eval, ih, jh]

theorem FormulaMatch.eval {γ : Tope k} {φ ψ : Tope (k + r)} (h : FormulaMatch γ r φ ψ)
    {c : Chain (k + r) n} (hc : γ.eval (c.map (ShapeTuple.weaken k r)) = true) :
    φ.eval c = ψ.eval c := by
  induction h with
  | top | bot => rfl
  | le h h' =>
    rw [Bool.eq_iff_iff, Tope.eval_le_eq_true_iff, Tope.eval_le_eq_true_iff]
    exact ⟨fun q i => by rw [← h.eval hc i, ← h'.eval hc i]; exact q i,
      fun q i => by rw [h.eval hc i, h'.eval hc i]; exact q i⟩
  | and _ _ ih jh | or _ _ ih jh =>
    simp only [Tope.eval, Tope.evalOn] at ih jh ⊢
    rw [ih, jh]

theorem ExprMatch.inst {γ : Tope k} {σ τ : ShapeTuple k l} (h : Agree γ σ τ)
    (e : IntervalExpr (l + r)) :
    ExprMatch γ r (e.subst (σ.extend r)) (e.subst (τ.extend r)) := by
  induction e with
  | zero => exact .old .zero .zero (same _)
  | one => exact .old .one .one (same _)
  | coord i =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [IntervalExpr.subst, ShapeTuple.extend_castAdd]
      exact .old _ _ (h _)
    · simp only [IntervalExpr.subst, ShapeTuple.extend_natAdd]
      exact .fresh _
  | meet _ _ ih jh => exact .meet ih jh
  | join _ _ ih jh => exact .join ih jh

theorem FormulaMatch.inst {γ : Tope k} {σ τ : ShapeTuple k l} (h : Agree γ σ τ)
    (φ : Tope (l + r)) : FormulaMatch γ r (φ.subst (σ.extend r)) (φ.subst (τ.extend r)) := by
  induction φ with
  | top => exact .top
  | bot => exact .bot
  | le => exact .le (.inst h _) (.inst h _)
  | and _ _ ih jh => exact .and ih jh
  | or _ _ ih jh => exact .or ih jh

/-! Template construction: concatenate the base slots of two independent witnesses.
Both projections keep the same fresh suffix. No deduplication is needed. -/

def pair (σ : ShapeTuple k l) (τ : ShapeTuple k m) : ShapeTuple k (l + m) :=
  Fin.addCases σ τ

def tail (l m : Nat) : ShapeTuple (l + m) m := fun i => .coord (i.natAdd l)

theorem pair_left (σ : ShapeTuple k l) (τ : ShapeTuple k m) :
    (pair σ τ).comp (ShapeTuple.weaken l m) = σ := by
  funext i
  simp [pair, ShapeTuple.comp, ShapeTuple.weaken, IntervalExpr.subst]

theorem pair_right (σ : ShapeTuple k l) (τ : ShapeTuple k m) :
    (pair σ τ).comp (tail l m) = τ := by
  funext i
  simp [pair, ShapeTuple.comp, tail, IntervalExpr.subst]

theorem Agree.pair {γ : Tope k} {σ τ : ShapeTuple k l} {s t : ShapeTuple k m}
    (h : Agree γ σ τ) (g : Agree γ s t) :
    Agree γ (pair σ s) (pair τ t) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [GuardPattern.pair, Fin.addCases_left]
    exact h _
  · simp only [GuardPattern.pair, Fin.addCases_right]
    exact g _

local instance : GuardAction IntervalExpr where
  subst σ a := a.subst σ
  subst_id := IntervalExpr.subst_id
  subst_comp := IntervalExpr.subst_comp

def Common (A : Nat → Type) [GuardAction A] (γ : Tope k) (r : Nat)
    (x y : A (k + r)) : Prop :=
  ∃ (l : Nat) (σ τ : ShapeTuple k l) (u : A (l + r)), Agree γ σ τ ∧
    GuardAction.subst (σ.extend r) u = x ∧ GuardAction.subst (τ.extend r) u = y

private theorem left {A : Nat → Type} [GuardAction A] (a : A (l + r))
    (σ : ShapeTuple k l) (s : ShapeTuple k m) :
    GuardAction.subst ((pair σ s).extend r)
      (GuardAction.subst ((ShapeTuple.weaken l m).extend r) a) =
      GuardAction.subst (σ.extend r) a := by
  rw [← GuardAction.subst_comp, ← ShapeTuple.extend_comp, pair_left]

private theorem right {A : Nat → Type} [GuardAction A] (b : A (m + r))
    (σ : ShapeTuple k l) (s : ShapeTuple k m) :
    GuardAction.subst ((pair σ s).extend r)
      (GuardAction.subst ((tail l m).extend r) b) =
      GuardAction.subst (s.extend r) b := by
  rw [← GuardAction.subst_comp, ← ShapeTuple.extend_comp, pair_right]

theorem Common.binary {A B : Nat → Type} [GuardAction A] [GuardAction B]
    {γ : Tope k} {a b c d : A (k + r)}
    (op : ∀ {n}, A n → A n → B n)
    (nat : ∀ {l m} (σ : ShapeTuple l m) (x y : A m),
      GuardAction.subst σ (op x y) = op (GuardAction.subst σ x) (GuardAction.subst σ y))
    (h : Common A γ r a c) (g : Common A γ r b d) :
    Common B γ r (op a b) (op c d) := by
  obtain ⟨l, σ, τ, u, hl, rfl, rfl⟩ := h
  obtain ⟨m, s, t, v, hm, rfl, rfl⟩ := g
  refine ⟨l + m, pair σ s, pair τ t,
    op (GuardAction.subst ((ShapeTuple.weaken l m).extend r) u)
       (GuardAction.subst ((tail l m).extend r) v), hl.pair hm, ?_, ?_⟩ <;>
    rw [nat, left, right]

private def single (a : IntervalExpr k) : ShapeTuple k 1 := fun _ => a

theorem ExprMatch.common {γ : Tope k} {a b : IntervalExpr (k + r)} (h : ExprMatch γ r a b) :
    Common IntervalExpr γ r a b := by
  induction h with
  | old a b h =>
    refine ⟨1, single a, single b, .coord ((0 : Fin 1).castAdd r), fun _ => h,
      ShapeTuple.extend_castAdd r (single a) 0, ShapeTuple.extend_castAdd r (single b) 0⟩
  | fresh i =>
    exact ⟨0, Fin.elim0, Fin.elim0, .coord (i.natAdd 0), fun j => Fin.elim0 j,
      ShapeTuple.extend_natAdd r (Fin.elim0 : ShapeTuple k 0) i,
      ShapeTuple.extend_natAdd r (Fin.elim0 : ShapeTuple k 0) i⟩
  | meet _ _ ih jh =>
    exact Common.binary (A := IntervalExpr) (B := IntervalExpr) IntervalExpr.meet
      (fun _ _ _ => rfl) ih jh
  | join _ _ ih jh =>
    exact Common.binary (A := IntervalExpr) (B := IntervalExpr) IntervalExpr.join
      (fun _ _ _ => rfl) ih jh

theorem FormulaMatch.common {γ : Tope k} {φ ψ : Tope (k + r)} (h : FormulaMatch γ r φ ψ) :
    Common Tope γ r φ ψ := by
  induction h with
  | top => exact ⟨0, Fin.elim0, Fin.elim0, .top, fun j => Fin.elim0 j, rfl, rfl⟩
  | bot => exact ⟨0, Fin.elim0, Fin.elim0, .bot, fun j => Fin.elim0 j, rfl, rfl⟩
  | le h g =>
    exact Common.binary (A := IntervalExpr) (B := Tope) Tope.le (fun _ _ _ => rfl)
      h.common g.common
  | and _ _ ih jh =>
    exact Common.binary (A := Tope) (B := Tope) Tope.and (fun _ _ _ => rfl) ih jh
  | or _ _ ih jh =>
    exact Common.binary (A := Tope) (B := Tope) Tope.or (fun _ _ _ => rfl) ih jh

theorem common_iff {γ : Tope k} {φ ψ : Tope (k + r)} :
    Common Tope γ r φ ψ ↔ FormulaMatch γ r φ ψ := by
  constructor
  · rintro ⟨l, σ, τ, u, h, rfl, rfl⟩
    exact FormulaMatch.inst h u
  · exact FormulaMatch.common

/-- Partial inverse to weakening. Failure means a fresh coordinate occurs. -/
def strip (k r : Nat) : IntervalExpr (k + r) → Option (IntervalExpr k)
  | .zero => some .zero
  | .one => some .one
  | .coord i => Fin.addCases (fun j => some (.coord j)) (fun _ => none) i
  | .meet a b => do return .meet (← strip k r a) (← strip k r b)
  | .join a b => do return .join (← strip k r a) (← strip k r b)

theorem strip_old (r : Nat) (a : IntervalExpr k) :
    strip k r (a.subst (ShapeTuple.weaken k r)) = some a := by
  induction a <;> simp_all [strip, IntervalExpr.subst, ShapeTuple.weaken]

theorem strip_sound (a : IntervalExpr (k + r)) (b : IntervalExpr k)
    (h : strip k r a = some b) : b.subst (ShapeTuple.weaken k r) = a := by
  induction a generalizing b with
  | zero | one => simp [strip] at h; subst b; rfl
  | coord i =>
    revert h
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [strip]; intro h; subst b; rfl
    · simp [strip]
  | meet x y hx hy | join x y hx hy =>
    cases hx' : strip k r x <;> cases hy' : strip k r y <;>
      simp [strip, hx', hy'] at h
    subst b
    rw [IntervalExpr.subst, hx _ hx', hy _ hy']

def oldTest (γ : Tope k) (r : Nat) (a b : IntervalExpr (k + r)) : Bool :=
  match strip k r a, strip k r b with
  | some x, some y => γ.checkEntails (.le x y) && γ.checkEntails (.le y x)
  | _, _ => false

theorem oldTest_sound {γ : Tope k} {a b : IntervalExpr (k + r)}
    (h : oldTest γ r a b = true) : ExprMatch γ r a b := by
  unfold oldTest at h
  split at h
  next x y hx hy =>
    rw [← strip_sound _ _ hx, ← strip_sound _ _ hy]
    rw [Bool.and_eq_true, Tope.checkEntails_eq_true_iff, Tope.checkEntails_eq_true_iff] at h
    exact .old _ _ h
  next => contradiction

/-- At an old subtree, compare both inequalities. Otherwise recurse through equal
constructors. Recursion on two old subtrees cannot accept a false comparison:
`ExprMatch.old_iff` proves the test there is exactly base shape equality. -/
def checkExpr (γ : Tope k) (r : Nat) (a b : IntervalExpr (k + r)) : Bool :=
  oldTest γ r a b || match a, b with
  | .coord i, .coord j => decide (i = j)
  | .meet x y, .meet s t => checkExpr γ r x s && checkExpr γ r y t
  | .join x y, .join s t => checkExpr γ r x s && checkExpr γ r y t
  | _, _ => false

theorem checkExpr_iff (γ : Tope k) (r : Nat) (a b : IntervalExpr (k + r)) :
    checkExpr γ r a b = true ↔ ExprMatch γ r a b := by
  constructor
  · induction a generalizing b with
    | zero | one =>
      rw [checkExpr.eq_def, Bool.or_eq_true_iff]
      rintro (h | h)
      · exact oldTest_sound h
      · cases b <;> contradiction
    | coord i =>
      rw [checkExpr.eq_def, Bool.or_eq_true_iff]
      rintro (h | h)
      · exact oldTest_sound h
      · cases b <;> try contradiction
        simp only [decide_eq_true_eq] at h
        subst i
        simpa only [ShapeTuple.extend_id, IntervalExpr.subst_id]
          using ExprMatch.inst (r := r) (γ := γ) (σ := ShapeTuple.id k) (τ := ShapeTuple.id k)
            (fun _ => same _) (.coord _)
    | meet x y hx hy | join x y hx hy =>
      rw [checkExpr.eq_def, Bool.or_eq_true_iff]
      rintro (h | h)
      · exact oldTest_sound h
      · cases b <;> try contradiction
        simp only [Bool.and_eq_true] at h
        first | exact .meet (hx _ h.1) (hy _ h.2) | exact .join (hx _ h.1) (hy _ h.2)
  · intro h
    induction h with
    | old x y h =>
      rw [checkExpr.eq_def, Bool.or_eq_true_iff]
      left
      simp only [oldTest, strip_old, Bool.and_eq_true, Tope.checkEntails_eq_true_iff]
      exact h
    | fresh i =>
      rw [checkExpr.eq_def, Bool.or_eq_true_iff]
      exact .inr (by simp)
    | meet _ _ ih jh | join _ _ ih jh =>
      rw [checkExpr.eq_def, Bool.or_eq_true_iff]
      exact .inr (by simp only [ih, jh]; rfl)

theorem ExprMatch.old_iff (γ : Tope k) (r : Nat) (a b : IntervalExpr k) :
    ExprMatch γ r (a.subst (ShapeTuple.weaken k r)) (b.subst (ShapeTuple.weaken k r)) ↔
      ShapeEqual γ a b := by
  refine ⟨fun h => ?_, ExprMatch.old a b⟩
  have q : ∀ n (c : Chain k n), γ.eval c = true → ∀ i, a.eval (c.vertex i) =
      b.eval (c.vertex i) := by
    intro n c hc i
    let σ : ShapeTuple k r := fun _ => .zero
    have he : (c.map σ.insert).map (ShapeTuple.weaken k r) = c := by
      rw [← Chain.map_comp, ShapeTuple.insert_weaken, Chain.map_id]
    have hm := h.eval (c := c.map σ.insert) (by rw [he]; exact hc) i
    rw [IntervalExpr.eval_subst, IntervalExpr.eval_subst] at hm
    have hw : (ShapeTuple.weaken k r).eval ((c.map σ.insert).vertex i) = c.vertex i :=
      congrArg (fun z => z.vertex i) he
    rw [hw] at hm
    exact hm
  exact ⟨fun n c hc => (Tope.eval_le_eq_true_iff ..).2 fun i =>
    Bool.le_of_eq (q n c hc i), fun n c hc => (Tope.eval_le_eq_true_iff ..).2 fun i =>
    Bool.le_of_eq (q n c hc i).symm⟩

theorem ExprMatch.boundary {γ : Tope k} {a b : IntervalExpr (k + r)} (h : ExprMatch γ r a b) :
    (strip k r a).isSome = (strip k r b).isSome := by
  induction h with
  | old => simp [strip_old]
  | fresh => rfl
  | meet _ _ ih jh | join _ _ ih jh =>
    have q (f : IntervalExpr k → IntervalExpr k → IntervalExpr k)
        (x y : Option (IntervalExpr k)) :
        (do return f (← x) (← y) : Option (IntervalExpr k)).isSome =
          (x.isSome && y.isSome) := by cases x <;> cases y <;> rfl
    simp only [strip, q, ih, jh]

def check (γ : Tope k) (r : Nat) : Tope (k + r) → Tope (k + r) → Bool
  | .top, .top | .bot, .bot => true
  | .le a b, .le c d => checkExpr γ r a c && checkExpr γ r b d
  | .and a b, .and c d | .or a b, .or c d => check γ r a c && check γ r b d
  | _, _ => false

theorem check_iff (γ : Tope k) (r : Nat) (φ ψ : Tope (k + r)) :
    check γ r φ ψ = true ↔ FormulaMatch γ r φ ψ := by
  constructor
  · induction φ generalizing ψ with
    | top => cases ψ <;> intro h <;> first | contradiction | exact .top
    | bot => cases ψ <;> intro h <;> first | contradiction | exact .bot
    | le =>
      cases ψ <;> intro h <;> try contradiction
      rw [check, Bool.and_eq_true, checkExpr_iff, checkExpr_iff] at h
      exact .le h.1 h.2
    | and _ _ ih jh | or _ _ ih jh =>
      cases ψ <;> intro h <;> try contradiction
      rw [check, Bool.and_eq_true] at h
      first | exact .and (ih _ h.1) (jh _ h.2) | exact .or (ih _ h.1) (jh _ h.2)
  · intro h
    induction h with
    | top | bot => rfl
    | le g h => rw [check, Bool.and_eq_true, checkExpr_iff, checkExpr_iff]; exact ⟨g, h⟩
    | and _ _ ih jh | or _ _ ih jh => rw [check, ih, jh]; rfl

theorem decide_common (γ : Tope k) (r : Nat) (φ ψ : Tope (k + r)) :
    check γ r φ ψ = true ↔ Common Tope γ r φ ψ := by
  rw [common_iff, check_iff]

/-- Simultaneous pattern test of ordered domains and patches. -/
def checks (γ : Tope k) (r : Nat) : List (Tope (k + r)) → List (Tope (k + r)) → Bool
  | [], [] => true
  | φ :: xs, ψ :: ys => check γ r φ ψ && checks γ r xs ys
  | _, _ => false

/-- One arity, two tuples and a list of templates, with literal instances on both sides. -/
def CommonList (γ : Tope k) (r : Nat) (xs ys : List (Tope (k + r))) : Prop :=
  ∃ (l : Nat) (σ τ : ShapeTuple k l) (us : List (Tope (l + r))), Agree γ σ τ ∧
    us.map (Tope.subst (σ.extend r)) = xs ∧ us.map (Tope.subst (τ.extend r)) = ys

theorem list_iff (γ : Tope k) (r : Nat) (xs ys : List (Tope (k + r))) :
    checks γ r xs ys = true ↔ CommonList γ r xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact fun _ => ⟨0, Fin.elim0, Fin.elim0, [], fun j => Fin.elim0 j, rfl, rfl⟩
      | cons => intro h; contradiction
    | cons φ xs ih =>
      cases ys with
      | nil => intro h; contradiction
      | cons ψ ys =>
        rw [checks, Bool.and_eq_true, decide_common]
        rintro ⟨⟨l, σ, τ, u, hw, rfl, rfl⟩, hh⟩
        obtain ⟨m, s, t, us, hg, rfl, rfl⟩ := ih ys hh
        refine ⟨l + m, pair σ s, pair τ t, u.subst ((ShapeTuple.weaken l m).extend r) ::
          us.map (Tope.subst ((tail l m).extend r)), hw.pair hg, ?_, ?_⟩ <;>
          simp only [List.map_cons, List.map_map, Function.comp_def, ← Tope.subst_comp,
            ← ShapeTuple.extend_comp, pair_left, pair_right] <;> rfl
  · rintro ⟨l, σ, τ, us, h, rfl, rfl⟩
    induction us with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, checks, Bool.and_eq_true, check_iff]
      exact ⟨FormulaMatch.inst h x, ih⟩

theorem map_equal {γ : Tope k} {σ τ : ShapeTuple k l} (h : Agree γ σ τ)
    (c : Chain k n) (hc : γ.eval c = true) : c.map σ = c.map τ :=
  Chain.ext (funext fun i => funext fun j => same_eval (h j) hc i)

/-- Chain test soundness, including order and multiplicity, in any dimension.
The base guard is tested before restricting to a domain or patch. -/
theorem checks_eval {γ : Tope k} {xs ys : List (Tope (k + r))}
    (h : checks γ r xs ys = true)
    {c : Chain (k + r) n} (hc : γ.eval (c.map (ShapeTuple.weaken k r)) = true) :
    xs.map (fun x => x.eval c) = ys.map (fun y => y.eval c) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [checks, Bool.and_eq_true, check_iff] at h
      rw [List.map_cons, List.map_cons, h.1.eval hc, ih h.2]

/-- Compare distinct substitutions of distinct old tuples. -/
theorem Agree.comp_both {γ : Tope k} {δ : Tope m}
    {σ τ : ShapeTuple k l} {ρ η : ShapeTuple m k}
    (h : Agree γ σ τ) (d : Agree δ ρ η) (hρ : δ.Entails (γ.subst ρ)) :
    Agree δ (ρ.comp σ) (η.comp τ) := by
  intro i
  have he : ∀ n (c : Chain m n), δ.eval c = true →
      (c.map (ρ.comp σ)) = c.map (η.comp τ) := by
    intro n c hc
    have p := hρ n c hc
    rw [Tope.eval_subst] at p
    rw [Chain.map_comp, Chain.map_comp, map_equal h (c.map ρ) p, map_equal d c hc]
  have eq : ∀ n (c : Chain m n), δ.eval c = true → ∀ j,
      ((ρ.comp σ) i).eval (c.vertex j) = ((η.comp τ) i).eval (c.vertex j) :=
    fun n c hc j => congrArg (fun z => z.vertex j i) (he n c hc)
  exact ⟨fun n c hc => (Tope.eval_le_eq_true_iff ..).2 fun j =>
    Bool.le_of_eq (eq n c hc j), fun n c hc => (Tope.eval_le_eq_true_iff ..).2 fun j =>
    Bool.le_of_eq (eq n c hc j).symm⟩

/-- Only the left map needs a guard proof: tuple agreement gives equal images
of every admitted chain. The right substitution is allowed to be syntactically distinct. -/
theorem checks_both {γ : Tope k} {δ : Tope m} {ρ η : ShapeTuple m k}
    (d : Agree δ ρ η) (hρ : δ.Entails (γ.subst ρ))
    {xs ys : List (Tope (k + r))} (h : checks γ r xs ys = true) :
    checks δ r (xs.map (Tope.subst (ρ.extend r))) (ys.map (Tope.subst (η.extend r))) = true := by
  obtain ⟨l, σ, τ, us, hw, rfl, rfl⟩ := (list_iff ..).mp h
  refine (list_iff ..).mpr ⟨l, ρ.comp σ, η.comp τ, us, hw.comp_both d hρ, ?_, ?_⟩ <;>
    simp only [List.map_map, Function.comp_def, ← Tope.subst_comp,
      ← ShapeTuple.extend_comp] <;> rfl

end RzkCore.C1.GuardPattern
