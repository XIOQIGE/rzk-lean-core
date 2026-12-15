import RzkCore.C1.Shape

/-!
# C1 positive tope entailment

Common specification `8c97f8ab716bc372`, structural metatheory §2 and
Theorem K §§3 and 5, reading edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`.
The decision tests disjunction on whole simplices, including generic edges.
-/

namespace RzkCore.C1

variable {k m l n : Nat}

/-- Positive formulas with interval inequalities in a fixed shape arity. -/
inductive Tope (k : Nat) where
  | top
  | bot
  | le (a b : IntervalExpr k)
  | and (φ ψ : Tope k)
  | or (φ ψ : Tope k)
  deriving DecidableEq, Repr

/-- The vertices in index order, with repeats retained. -/
def Chain.vertices (c : Chain k n) : List (Point k) :=
  List.ofFn c.vertex

/-- Test each atom on the whole list before applying logical connectives. -/
def Tope.evalOn (vertices : List (Point k)) : Tope k → Bool
  | .top => true
  | .bot => false
  | .le a b => vertices.all fun x => decide (a.eval x ≤ b.eval x)
  | .and φ ψ => φ.evalOn vertices && ψ.evalOn vertices
  | .or φ ψ => φ.evalOn vertices || ψ.evalOn vertices

/-- Truth on a nonempty weak chain. -/
def Tope.eval (φ : Tope k) (c : Chain k n) : Bool :=
  φ.evalOn c.vertices

theorem Tope.eval_le_eq_true_iff (a b : IntervalExpr k) (c : Chain k n) :
    (Tope.le a b).eval c = true ↔ ∀ i, a.eval (c.vertex i) ≤ b.eval (c.vertex i) := by
  simp only [Tope.eval, Tope.evalOn, Chain.vertices, List.all_eq_true, decide_eq_true_eq,
    List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩

/-- Truth depends only on which vertices occur, irrespective of their multiplicities. -/
theorem Tope.evalOn_eq_of_same_vertices (φ : Tope k) {xs ys : List (Point k)}
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : φ.evalOn xs = φ.evalOn ys := by
  induction φ with
  | top | bot => rfl
  | le a b =>
    simp only [evalOn]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, h]
  | and _ _ hφ hψ | or _ _ hφ hψ => simp only [evalOn, hφ, hψ]

theorem Tope.eval_eq_of_same_vertices (φ : Tope k) {c : Chain k n} {d : Chain k m}
    (h : ∀ x, (∃ i, c.vertex i = x) ↔ ∃ i, d.vertex i = x) : φ.eval c = φ.eval d :=
  φ.evalOn_eq_of_same_vertices (by simpa only [Chain.vertices, List.mem_ofFn] using h)

/-- Simultaneous replacement of coordinates leaves the formula constructors intact. -/
def Tope.subst (σ : ShapeTuple m k) : Tope k → Tope m
  | .top => .top
  | .bot => .bot
  | .le a b => .le (a.subst σ) (b.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)

@[simp] theorem Tope.subst_id (φ : Tope k) :
    φ.subst (ShapeTuple.id k) = φ := by
  induction φ <;> simp_all only [subst, IntervalExpr.subst_id]

theorem Tope.subst_comp (φ : Tope k) (τ : ShapeTuple l m) (σ : ShapeTuple m k) :
    φ.subst (τ.comp σ) = (φ.subst σ).subst τ := by
  induction φ <;> simp_all only [subst, IntervalExpr.subst_comp]

theorem Tope.eval_subst (φ : Tope k) (σ : ShapeTuple m k) (c : Chain m n) :
    (φ.subst σ).eval c = φ.eval (c.map σ) := by
  induction φ with
  | top | bot => rfl
  | le a b =>
    rw [subst, Bool.eq_iff_iff, eval_le_eq_true_iff, eval_le_eq_true_iff]
    simp only [IntervalExpr.eval_subst, Chain.map_vertex]
  | and _ _ hφ hψ | or _ _ hφ hψ =>
    simp only [subst, eval, evalOn] at hφ hψ ⊢
    rw [hφ, hψ]

/-- Semantic entailment quantifies over weak chains of every simplex dimension. -/
def Tope.Entails (φ ψ : Tope k) : Prop :=
  ∀ (n : Nat) (c : Chain k n), φ.eval c = true → ψ.eval c = true

theorem Tope.Entails.subst {φ ψ : Tope k} (h : φ.Entails ψ) (σ : ShapeTuple m k) :
    (φ.subst σ).Entails (ψ.subst σ) := by
  intro n c hc
  rw [Tope.eval_subst] at hc ⊢
  exact h n (c.map σ) hc

/-! ## Strict chains -/

/-- Strict coordinatewise order. -/
def Point.lt (x y : Point k) : Prop := x.le y ∧ x ≠ y

local instance : DecidableEq (Point k) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext, fun h i => congrFun h i⟩

local instance (x y : Point k) : Decidable (x.lt y) :=
  inferInstanceAs (Decidable ((∀ i, x i ≤ y i) ∧ x ≠ y))

/-- Number of coordinates equal to one. -/
private def weight (x : Point k) : Nat :=
  (List.ofFn fun i => (x i).toNat).sum

private theorem weight_le (x : Point k) : weight x ≤ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, List.ofFn_succ, List.sum_cons]
    have h := ih (fun i => x i.succ)
    have h0 := Bool.toNat_le (x 0)
    simp only [weight] at h
    omega

private theorem toNat_mono : ∀ a b : Bool, a ≤ b → a.toNat ≤ b.toNat := by decide

private theorem eq_of_toNat_eq : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide

private theorem weight_mono_eq (x y : Point k) (h : x.le y) :
    weight x ≤ weight y ∧ (weight x = weight y → x = y) := by
  induction k with
  | zero =>
    have he : x = y := funext fun i => Fin.elim0 i
    simp [he]
  | succ k ih =>
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ)
    have h0 := toNat_mono (x 0) (y 0) (h 0)
    dsimp only [weight] at ht ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons]
    refine ⟨by omega, fun he => ?_⟩
    funext i
    have hHead := eq_of_toNat_eq (x 0) (y 0) (by omega)
    have hTail := ht.2 (by omega)
    exact Fin.cases hHead (fun i => congrFun hTail i) i

private theorem weight_lt (x y : Point k) (h : x.lt y) : weight x < weight y :=
  let hw := weight_mono_eq x y h.1
  Nat.lt_of_le_of_ne hw.1 fun he => h.2 (hw.2 he)

/-- A strict list has a distinct increasing vertex at every step. -/
def IsStrictChain (xs : List (Point k)) : Prop :=
  xs ≠ [] ∧ xs.Pairwise Point.lt

private theorem length_add_weight_le (x : Point k) (xs : List (Point k))
    (h : (x :: xs).Pairwise Point.lt) : xs.length + weight x ≤ k := by
  induction xs generalizing x with
  | nil => simpa using weight_le x
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    have hxy := weight_lt x y (h.1 y (by simp))
    have ht := ih y h.2
    simp only [List.length_cons]
    omega

/-- Each strict step raises the number of ones, so a chain has at most `k + 1` vertices. -/
theorem IsStrictChain.length_le {xs : List (Point k)} (h : IsStrictChain xs) :
    xs.length ≤ k + 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have ht := length_add_weight_le x xs h.2
    simp only [List.length_cons]
    omega

private def points : (k : Nat) → List (Point k)
  | 0 => [Fin.elim0]
  | k + 1 => (points k).flatMap fun x => [Fin.cases false x, Fin.cases true x]

private theorem mem_points (x : Point k) : x ∈ points k := by
  induction k with
  | zero =>
    have he : Fin.elim0 = x := funext fun i => Fin.elim0 i
    simp [points, he]
  | succ k ih =>
    have he : Fin.cases (x 0) (fun i => x i.succ) = x := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [points, List.mem_flatMap]
    refine ⟨_, ih (fun i => x i.succ), ?_⟩
    rw [← he]
    cases x 0 <;> simp

/-- Build longer lists by adjoining a vertex strictly below the already enumerated tail. -/
private def strictLists (k : Nat) : Nat → List (List (Point k))
  | 0 => [[]]
  | n + 1 => (strictLists k n).flatMap fun xs =>
    ((points k).filter fun x => xs.all fun y => decide (x.lt y)).map (· :: xs)

private theorem mem_strictLists {xs : List (Point k)} :
    xs ∈ strictLists k n ↔ xs.length = n ∧ xs.Pairwise Point.lt := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [strictLists]
  | succ n ih =>
    constructor
    · intro h
      simp only [strictLists, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨ys, hys, x, ⟨_, hx⟩, rfl⟩ := h
      obtain ⟨hlen, hp⟩ := ih.mp hys
      exact ⟨by simp [hlen], List.pairwise_cons.mpr ⟨hx, hp⟩⟩
    · rintro ⟨hlen, hp⟩
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hp
        simp only [strictLists, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.all_eq_true, decide_eq_true_eq]
        exact ⟨xs, ih.mpr ⟨by simpa using hlen, ht⟩, x, ⟨mem_points x, hx⟩, rfl⟩

/-- Enumerate the nonempty strict chains in lengths one through `k + 1`. -/
def strictChains (k : Nat) : List (List (Point k)) :=
  (List.range (k + 1)).flatMap fun n => strictLists k (n + 1)

theorem mem_strictChains_iff {xs : List (Point k)} :
    xs ∈ strictChains k ↔ IsStrictChain xs := by
  simp only [strictChains, List.mem_flatMap, List.mem_range, mem_strictLists]
  constructor
  · rintro ⟨n, _, hlen, hp⟩
    exact ⟨List.length_pos_iff.mp (by omega), hp⟩
  · intro h
    have hpos := List.length_pos_iff.mpr h.1
    have hlen := h.length_le
    exact ⟨xs.length - 1, by omega, by omega, h.2⟩

private theorem eraseDups_pairwise_strict {xs : List (Point k)}
    (h : xs.Pairwise Point.le) : xs.eraseDups.Pairwise Point.lt := by
  induction hl : xs.length using Nat.strongRecOn generalizing xs with
  | ind len ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.pairwise_cons]
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
      refine ⟨fun y hy => ?_, ih _ ?_ (ht.sublist List.filter_sublist) rfl⟩
      · obtain ⟨hmem, hne⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hy)
        refine ⟨hx y hmem, fun he => ?_⟩
        simp [he] at hne
      · have hf := (List.filter_sublist (l := xs) (p := fun y => !(y == x))).length_le
        simp only [List.length_cons] at hl
        omega

private theorem Chain.vertices_pairwise (c : Chain k n) : c.vertices.Pairwise Point.le := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Chain.vertices, List.getElem_ofFn]
  exact c.monotone (Nat.le_of_lt hij)

/-- Remove repeated vertices while retaining the order of first occurrences. -/
def Chain.strictVertices (c : Chain k n) : List (Point k) :=
  c.vertices.eraseDups

theorem Chain.mem_strictVertices_iff (c : Chain k n) {x : Point k} :
    x ∈ c.strictVertices ↔ ∃ i, c.vertex i = x := by
  simp only [Chain.strictVertices, List.mem_eraseDups, Chain.vertices, List.mem_ofFn]

theorem Chain.isStrictChain_strictVertices (c : Chain k n) : IsStrictChain c.strictVertices := by
  refine ⟨fun h => ?_, eraseDups_pairwise_strict c.vertices_pairwise⟩
  have hmem := c.mem_strictVertices_iff.mpr ⟨0, rfl⟩
  simp [h] at hmem

theorem Tope.eval_strictVertices (φ : Tope k) (c : Chain k n) :
    φ.evalOn c.strictVertices = φ.eval c :=
  φ.evalOn_eq_of_same_vertices fun _ => List.mem_eraseDups

private def chainOfCons (x : Point k) (xs : List (Point k))
    (h : (x :: xs).Pairwise Point.le) : Chain k xs.length where
  vertex i := (x :: xs)[i.val]
  monotone := by
    intro i j hij
    have hle : i.val ≤ j.val := hij
    rcases Nat.eq_or_lt_of_le hle with he | hl
    · obtain rfl := Fin.ext he
      exact Point.le_refl _
    · exact List.pairwise_iff_getElem.mp h i.val j.val i.isLt j.isLt hl

private theorem chainOfCons_vertices (x : Point k) (xs : List (Point k))
    (h : (x :: xs).Pairwise Point.le) : (chainOfCons x xs h).vertices = x :: xs := by
  change (List.ofFn fun i : Fin (x :: xs).length => (x :: xs)[i.val]) = x :: xs
  exact List.ofFn_getElem

/-- Return the first strict chain satisfying the premise and refuting the conclusion. -/
def Tope.findCounterexample (φ ψ : Tope k) : Option (List (Point k)) :=
  (strictChains k).find? fun xs => φ.evalOn xs && !ψ.evalOn xs

theorem Tope.findCounterexample_sound {φ ψ : Tope k} {xs : List (Point k)}
    (h : φ.findCounterexample ψ = some xs) :
    IsStrictChain xs ∧ φ.evalOn xs = true ∧ ψ.evalOn xs = false := by
  refine ⟨mem_strictChains_iff.mp (List.mem_of_find?_eq_some h), ?_⟩
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using List.find?_some h

/-- Check entailment on the complete finite strict-chain enumeration. -/
def Tope.checkEntails (φ ψ : Tope k) : Bool :=
  (φ.findCounterexample ψ).isNone

theorem Tope.checkEntails_eq_true_iff (φ ψ : Tope k) :
    φ.checkEntails ψ = true ↔ φ.Entails ψ := by
  simp only [checkEntails, Option.isNone_iff_eq_none, findCounterexample, List.find?_eq_none,
    mem_strictChains_iff, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.ne_false_iff]
  constructor
  · intro h n c hc
    have hstrict := h c.strictVertices c.isStrictChain_strictVertices
    rw [φ.eval_strictVertices, ψ.eval_strictVertices] at hstrict
    exact hstrict hc
  · intro h xs hs hφ
    cases xs with
    | nil => exact (hs.1 rfl).elim
    | cons x xs =>
      let c := chainOfCons x xs (hs.2.imp fun h => h.1)
      have hv : c.vertices = x :: xs := chainOfCons_vertices _ _ _
      have hc : φ.eval c = true := by simpa only [eval, hv] using hφ
      simpa only [eval, hv] using h _ c hc

end RzkCore.C1
