import RzkCore.Cube

/-!
# C1 interval expressions and chain actions

Common specification 8c97f8ab716bc372 and structural metatheory §2,
reading edition d63a8dfb6a436b5d542b22ddfd3334722b48b9c6.
Tuple maps here are the raw shape components. Guard entailment is a
separate premise for a shape map between restricted contexts.
-/

namespace RzkCore.C1

/-- A Boolean vertex of the cube with `k` coordinates. -/
abbrev Point (k : Nat) := Fin k → Bool

/-- Coordinatewise order with `false ≤ true`. -/
def Point.le {k : Nat} (x y : Point k) : Prop :=
  ∀ i, x i ≤ y i

theorem Point.le_refl {k : Nat} (x : Point k) : x.le x :=
  fun i => Bool.le_refl (x i)

/-- Interval lattice expressions scoped by their number of coordinates. -/
inductive IntervalExpr (k : Nat) where
  | zero
  | one
  | coord (i : Fin k)
  | meet (a b : IntervalExpr k)
  | join (a b : IntervalExpr k)
  deriving DecidableEq, Repr

/-- A tuple from dimension `m` to dimension `k` gives a source expression
for each target coordinate. -/
abbrev ShapeTuple (m k : Nat) := Fin k → IntervalExpr m

variable {k m l n : Nat}

def IntervalExpr.eval (x : Point k) : IntervalExpr k → Bool
  | .zero => false
  | .one => true
  | .coord i => x i
  | .meet a b => a.eval x && b.eval x
  | .join a b => a.eval x || b.eval x

private theorem and_mono :
    ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) := by decide

private theorem or_mono :
    ∀ a b c d : Bool, a ≤ c → b ≤ d → (a || b) ≤ (c || d) := by decide

theorem IntervalExpr.eval_mono (e : IntervalExpr k) {x y : Point k} (h : x.le y) :
    e.eval x ≤ e.eval y := by
  induction e with
  | zero => exact Bool.le_refl false
  | one => exact Bool.le_refl true
  | coord i => exact h i
  | meet a b ha hb => exact and_mono (a.eval x) (b.eval x) (a.eval y) (b.eval y) ha hb
  | join a b ha hb => exact or_mono (a.eval x) (b.eval x) (a.eval y) (b.eval y) ha hb

/-- Replace every coordinate simultaneously, returning its component unchanged. -/
def IntervalExpr.subst (σ : ShapeTuple m k) : IntervalExpr k → IntervalExpr m
  | .zero => .zero
  | .one => .one
  | .coord i => σ i
  | .meet a b => .meet (a.subst σ) (b.subst σ)
  | .join a b => .join (a.subst σ) (b.subst σ)

def ShapeTuple.id (k : Nat) : ShapeTuple k k := IntervalExpr.coord

/-- Compose `σ` after `τ`, following the argument order of `CubeSubst.comp`. -/
def ShapeTuple.comp (τ : ShapeTuple l m) (σ : ShapeTuple m k) : ShapeTuple l k :=
  fun i => (σ i).subst τ

def ShapeTuple.eval (σ : ShapeTuple m k) (x : Point m) : Point k :=
  fun i => (σ i).eval x

theorem ShapeTuple.eval_mono (σ : ShapeTuple m k) {x y : Point m} (h : x.le y) :
    (σ.eval x).le (σ.eval y) :=
  fun i => (σ i).eval_mono h

@[simp] theorem IntervalExpr.subst_id (e : IntervalExpr k) :
    e.subst (ShapeTuple.id k) = e := by
  induction e <;> simp_all [subst, ShapeTuple.id]

theorem IntervalExpr.subst_comp (e : IntervalExpr k) (τ : ShapeTuple l m)
    (σ : ShapeTuple m k) :
    e.subst (τ.comp σ) = (e.subst σ).subst τ := by
  induction e <;> simp_all [subst, ShapeTuple.comp]

theorem IntervalExpr.eval_subst (e : IntervalExpr k) (σ : ShapeTuple m k) (x : Point m) :
    (e.subst σ).eval x = e.eval (σ.eval x) := by
  induction e <;> simp_all [subst, eval, ShapeTuple.eval]

@[simp] theorem ShapeTuple.id_comp (σ : ShapeTuple m k) : (ShapeTuple.id m).comp σ = σ :=
  funext fun i => (σ i).subst_id

@[simp] theorem ShapeTuple.comp_id (σ : ShapeTuple m k) : σ.comp (ShapeTuple.id k) = σ :=
  rfl

theorem ShapeTuple.comp_assoc {j : Nat} (υ : ShapeTuple j l) (τ : ShapeTuple l m)
    (σ : ShapeTuple m k) :
    (υ.comp τ).comp σ = υ.comp (τ.comp σ) :=
  funext fun i => (σ i).subst_comp υ τ

@[simp] theorem ShapeTuple.eval_id (x : Point k) : (ShapeTuple.id k).eval x = x :=
  rfl

theorem ShapeTuple.eval_comp (τ : ShapeTuple l m) (σ : ShapeTuple m k) (x : Point l) :
    (τ.comp σ).eval x = σ.eval (τ.eval x) :=
  funext fun i => (σ i).eval_subst τ x

/-- A horizontal `n`-simplex with `n + 1` weakly increasing vertices.
The index retains repeated vertices. -/
structure Chain (k n : Nat) where
  vertex : Fin (n + 1) → Point k
  monotone : ∀ ⦃a b⦄, a ≤ b → (vertex a).le (vertex b)

theorem Chain.ext {c d : Chain k n} (h : c.vertex = d.vertex) : c = d := by
  cases c
  cases d
  cases h
  rfl

/-- The image uses the original index even when the tuple identifies vertices. -/
def Chain.map (c : Chain m n) (σ : ShapeTuple m k) : Chain k n where
  vertex a := σ.eval (c.vertex a)
  monotone := fun {_ _} h => σ.eval_mono (c.monotone h)

@[simp] theorem Chain.map_vertex (c : Chain m n) (σ : ShapeTuple m k)
    (a : Fin (n + 1)) : (c.map σ).vertex a = σ.eval (c.vertex a) :=
  rfl

@[simp] theorem Chain.map_id (c : Chain k n) : c.map (ShapeTuple.id k) = c := by
  cases c
  rfl

theorem Chain.map_comp (c : Chain l n) (τ : ShapeTuple l m) (σ : ShapeTuple m k) :
    c.map (τ.comp σ) = (c.map τ).map σ :=
  Chain.ext (funext fun a => ShapeTuple.eval_comp τ σ (c.vertex a))

/-- Repeat the interval coordinate in each target position. -/
def ShapeTuple.diagonal (k : Nat) : ShapeTuple 1 k :=
  fun _ => .coord 0

/-- The diagonal repeats the input value at each vertex and coordinate. -/
theorem Chain.map_diagonal (c : Chain 1 n) (a : Fin (n + 1)) (i : Fin k) :
    (c.map (ShapeTuple.diagonal k)).vertex a i = c.vertex a 0 :=
  rfl

/-- A tuple whose image is the specified Boolean vertex. -/
def ShapeTuple.constant (x : Point k) : ShapeTuple m k :=
  fun i => if x i then .one else .zero

@[simp] theorem ShapeTuple.eval_constant (x : Point k) (y : Point m) :
    (ShapeTuple.constant x).eval y = x := by
  funext i
  cases h : x i <;> simp [constant, eval, IntervalExpr.eval, h]

/-- Repeat a single point at every index. -/
def Chain.constant (x : Point k) (n : Nat) : Chain k n where
  vertex _ := x
  monotone := fun {_ _} _ => x.le_refl

theorem Chain.map_constant (c : Chain m n) (x : Point k) :
    c.map (ShapeTuple.constant x) = Chain.constant x n :=
  Chain.ext (funext fun a => ShapeTuple.eval_constant x (c.vertex a))

/-! ## Shared interval fragment of the cube checker -/

/-- Regard the coordinate list as a legacy context of interval variables. -/
def intervalCubeCtx (k : Nat) : CubeCtx :=
  List.replicate k .interval

/-- Translate endpoints and coordinate projections into the shared cube
signature. The lattice constructors have no corresponding cube terms. -/
def IntervalExpr.toCube : IntervalExpr k → Option CubeTerm
  | .zero => some .zero
  | .one => some .one
  | .coord i => some (.var i.val)
  | .meet _ _ | .join _ _ => none

theorem IntervalExpr.toCube_typing {e : IntervalExpr k} {t : CubeTerm}
    (h : e.toCube = some t) : CubeTyping (intervalCubeCtx k) t .interval := by
  cases e with
  | zero => cases h; exact .zero
  | one => cases h; exact .one
  | coord i =>
    cases h
    exact .var (by simp [intervalCubeCtx, i.isLt])
  | meet | join => contradiction

theorem IntervalExpr.toCube_checked {e : IntervalExpr k} {t : CubeTerm}
    (h : e.toCube = some t) : checkCubeTyping (intervalCubeCtx k) t .interval = true :=
  checkCubeTyping_complete (toCube_typing h)

/-- Shared terms commute with substitution when the cube substitution agrees
with the tuple at every in-scope coordinate. -/
theorem IntervalExpr.toCube_subst (σ : ShapeTuple m k)
    (τ : CubeSubst (intervalCubeCtx m) (intervalCubeCtx k))
    (agree : ∀ i, (σ i).toCube = some (τ.apply i.val))
    {e : IntervalExpr k} {t : CubeTerm} (h : e.toCube = some t) :
    (e.subst σ).toCube = some (t.subst τ) := by
  cases e with
  | zero | one => cases h; rfl
  | coord i => cases h; exact agree i
  | meet | join => contradiction

end RzkCore.C1
