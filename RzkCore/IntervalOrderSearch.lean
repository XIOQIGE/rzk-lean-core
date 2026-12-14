import RzkCore.Tope

/-!
# Interval order certificate search

Search the finite graph of syntactically matching interval terms from the query,
the top-level order assumptions, and the two endpoints. Floyd–Warshall updates
a finite table of certificates, processing each vertex once as a pivot. The
graph contains one edge for each such assumption and the reflexivity and endpoint laws. Search
requires the whole context to pass `Tope.checkScope`, as does `verifyTopeCert`.
Well-sorted non-order assumptions retain their positions and contribute no edges
or vertices. Non-order goals, ill-sorted inputs, and unreachable inequalities
return `none`. For a well-sorted inequality, failure means the target is
unreachable from the source in this graph.
-/

namespace RzkCore.IntervalOrderSearch

private def orderEndpoints : Tope → List CubeTerm
  | .le r s => [r, s]
  | _ => []

/-- The vertices for an order query, with repeated syntactic terms removed. -/
def vertices (Φ : TopeCtx) (r s : CubeTerm) : List CubeTerm :=
  (r :: s :: .zero :: .one :: Φ.flatMap orderEndpoints).eraseDups

/-- Primitive order edges. The assumption index refers to the original context. -/
inductive Edge (Φ : TopeCtx) : CubeTerm → CubeTerm → Prop where
  | assume {r s : CubeTerm} (i : Nat) : Φ[i]? = some (.le r s) → Edge Φ r s
  | refl (r : CubeTerm) : Edge Φ r r
  | zero (s : CubeTerm) : Edge Φ .zero s
  | one (r : CubeTerm) : Edge Φ r .one

/-- Reflexive transitive closure on the indicated vertices, with reflexivity in `Edge`. -/
inductive Reachable (Φ : TopeCtx) (vs : List CubeTerm) : CubeTerm → CubeTerm → Prop where
  | edge {r s : CubeTerm} : r ∈ vs → s ∈ vs → Edge Φ r s → Reachable Φ vs r s
  | trans {r m s : CubeTerm} : Reachable Φ vs r m → Reachable Φ vs m s → Reachable Φ vs r s

private theorem Reachable.endpoints {Φ : TopeCtx} {vs : List CubeTerm} {r s : CubeTerm}
    (h : Reachable Φ vs r s) : r ∈ vs ∧ s ∈ vs := by
  induction h with
  | edge hr hs _ => exact ⟨hr, hs⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

private theorem left_mem (Φ : TopeCtx) (r s : CubeTerm) : r ∈ vertices Φ r s := by
  simp [vertices]

private theorem right_mem (Φ : TopeCtx) (r s : CubeTerm) : s ∈ vertices Φ r s := by
  simp [vertices]

private theorem vertex_sorted {Ξ : CubeCtx} {Φ : TopeCtx} {r s v : CubeTerm}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hgoal : (Tope.le r s).checkScope Ξ = true)
    (hv : v ∈ vertices Φ r s) : checkCubeTyping Ξ v .interval = true := by
  simp only [vertices, List.mem_eraseDups, List.mem_cons, List.mem_flatMap] at hv
  simp only [Tope.checkScope, Bool.and_eq_true] at hgoal
  rcases hv with (rfl | rfl | rfl | rfl | ⟨φ, hφ, hv⟩)
  · exact hgoal.1
  · exact hgoal.2
  · rfl
  · rfl
  have hφ := List.all_eq_true.mp hΦ φ hφ
  cases φ <;> simp [orderEndpoints] at hv
  simp only [Tope.checkScope, Bool.and_eq_true] at hφ
  rcases hv with rfl | rfl
  · exact hφ.1
  · exact hφ.2

private def direct (Φ : TopeCtx) (r s : CubeTerm) : Option TopeCert :=
  if r = s then some .leRefl
  else if r = .zero then some .leZero
  else if s = .one then some .leOne
  else (Φ.idxOf? (.le r s)).map TopeCert.assume

private theorem idxOf_get {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α} {i : Nat}
    (h : xs.idxOf? a = some i) : xs[i]? = some a := by
  obtain ⟨hi, he, _⟩ := List.idxOf?_eq_some_iff.mp h
  exact List.getElem?_eq_some_iff.mpr ⟨hi, he⟩

private theorem verify_refl {Ξ : CubeCtx} {Φ : TopeCtx} {r : CubeTerm}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hr : checkCubeTyping Ξ r .interval = true) :
    verifyTopeCert Ξ Φ .leRefl (.le r r) = true := by
  change (Φ.all (Tope.checkScope Ξ) && ((checkCubeTyping Ξ r .interval &&
    checkCubeTyping Ξ r .interval) && decide (r = r))) = true
  simp [hΦ, hr]

private theorem verify_zero {Ξ : CubeCtx} {Φ : TopeCtx} {s : CubeTerm}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hs : checkCubeTyping Ξ s .interval = true) :
    verifyTopeCert Ξ Φ .leZero (.le .zero s) = true := by
  change (Φ.all (Tope.checkScope Ξ) && ((true && checkCubeTyping Ξ s .interval) &&
    checkCubeTyping Ξ s .interval)) = true
  simp [hΦ, hs]

private theorem verify_one {Ξ : CubeCtx} {Φ : TopeCtx} {r : CubeTerm}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hr : checkCubeTyping Ξ r .interval = true) :
    verifyTopeCert Ξ Φ .leOne (.le r .one) = true := by
  change (Φ.all (Tope.checkScope Ξ) && ((checkCubeTyping Ξ r .interval && true) &&
    checkCubeTyping Ξ r .interval)) = true
  simp [hΦ, hr]

private theorem verify_assume {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} {i : Nat}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hr : checkCubeTyping Ξ r .interval = true)
    (hs : checkCubeTyping Ξ s .interval = true) (hi : Φ[i]? = some (.le r s)) :
    verifyTopeCert Ξ Φ (.assume i) (.le r s) = true := by
  change (Φ.all (Tope.checkScope Ξ) && ((checkCubeTyping Ξ r .interval &&
    checkCubeTyping Ξ s .interval) && (match Φ[i]? with
      | some φ => decide (φ = .le r s)
      | none => false))) = true
  simp [hΦ, hr, hs, hi]

private theorem verify_trans {Ξ : CubeCtx} {Φ : TopeCtx} {r m s : CubeTerm} {c d : TopeCert}
    (hr : checkCubeTyping Ξ r .interval = true) (hs : checkCubeTyping Ξ s .interval = true)
    (hc : verifyTopeCert Ξ Φ c (.le r m) = true) (hd : verifyTopeCert Ξ Φ d (.le m s) = true) :
    verifyTopeCert Ξ Φ (.leTrans m c d) (.le r s) = true := by
  unfold verifyTopeCert at *
  simp only [Bool.and_eq_true] at hc hd
  rw [Bool.and_eq_true]
  refine ⟨hc.1, ?_⟩
  change ((checkCubeTyping Ξ r .interval && checkCubeTyping Ξ s .interval) && (_ && _)) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨hr, hs⟩, hc.2, hd.2⟩

private theorem direct_sound {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} {c : TopeCert}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hr : checkCubeTyping Ξ r .interval = true)
    (hs : checkCubeTyping Ξ s .interval = true) (h : direct Φ r s = some c) :
    Edge Φ r s ∧ verifyTopeCert Ξ Φ c (.le r s) = true := by
  unfold direct at h
  split at h
  · next he =>
      subst s
      cases h
      exact ⟨.refl r, verify_refl hΦ hr⟩
  split at h
  · next he =>
      subst r
      cases h
      exact ⟨.zero s, verify_zero hΦ hs⟩
  split at h
  · next he =>
      subst s
      cases h
      exact ⟨.one r, verify_one hΦ hr⟩
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hget := idxOf_get hi
  exact ⟨.assume i hget, verify_assume hΦ hr hs hget⟩

private theorem direct_complete {Φ : TopeCtx} {r s : CubeTerm} (h : Edge Φ r s) :
    (direct Φ r s).isSome = true := by
  cases h with
  | refl => simp [direct]
  | zero =>
      unfold direct
      split <;> simp_all
  | one =>
      unfold direct
      split
      · rfl
      · split <;> simp_all
  | assume i hi =>
      have hmem := List.mem_of_getElem? hi
      have hidx := List.isSome_idxOf?.mpr hmem
      simp only [direct]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      · simpa using hidx

private abbrev Table := CubeTerm → CubeTerm → Option TopeCert

private abbrev Matrix := Array (Array (Option TopeCert))

/-- Materialize the table before processing the next pivot. -/
private def cache (vs : List CubeTerm) (entry : Table) : Matrix :=
  let terms := vs.toArray
  terms.map fun r => terms.map fun s => entry r s

private def lookup (vs : List CubeTerm) (rows : Matrix) : Table :=
  fun r s => do
    let i ← vs.idxOf? r
    let j ← vs.idxOf? s
    let row ← rows[i]?
    (row[j]?).join

private theorem cache_apply {vs : List CubeTerm} {r s : CubeTerm} (entry : Table)
    (hr : r ∈ vs) (hs : s ∈ vs) : lookup vs (cache vs entry) r s = entry r s := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hr)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hs)
  simp [lookup, cache, hi, hj, idxOf_get hi, idxOf_get hj]

/-- Keep an existing certificate or join two earlier certificates through `m`. -/
private def via (prev : Table) (m r s : CubeTerm) : Option TopeCert :=
  match prev r s with
  | some c => some c
  | none => do
      let c ← prev r m
      let d ← prev m s
      some (.leTrans m c d)

private def close (vs : List CubeTerm) (initial : Matrix) : List CubeTerm → Matrix
  | [] => initial
  | m :: ms => close vs (cache vs (via (lookup vs initial) m)) ms

/-- Every successful entry records a graph derivation and an accepted certificate. -/
private def TableSound (Ξ : CubeCtx) (Φ : TopeCtx) (vs : List CubeTerm) (entry : Table) : Prop :=
  ∀ ⦃r s c⦄, r ∈ vs → s ∈ vs → entry r s = some c →
    Reachable Φ vs r s ∧ verifyTopeCert Ξ Φ c (.le r s) = true

private theorem close_sound {Ξ : CubeCtx} {Φ : TopeCtx} {vs : List CubeTerm} {initial : Matrix}
    (sorted : ∀ v ∈ vs, checkCubeTyping Ξ v .interval = true)
    (pivots : List CubeTerm) (hp : ∀ m ∈ pivots, m ∈ vs)
    (h : TableSound Ξ Φ vs (lookup vs initial)) :
    TableSound Ξ Φ vs (lookup vs (close vs initial pivots)) := by
  induction pivots generalizing initial with
  | nil => exact h
  | cons m ms ih =>
      have hm := hp m (by simp)
      apply ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
      intro r s c hr hs hc
      rw [cache_apply _ hr hs] at hc
      unfold via at hc
      cases hkeep : lookup vs initial r s with
      | some kept =>
          simp [hkeep] at hc
          subst c
          exact h hr hs hkeep
      | none =>
          cases hl : lookup vs initial r m with
          | none => simp [hkeep, hl] at hc
          | some l =>
              cases hr' : lookup vs initial m s with
              | none => simp [hkeep, hl, hr'] at hc
              | some right =>
                  simp [hkeep, hl, hr'] at hc
                  subst c
                  obtain ⟨hleft, hcheckLeft⟩ := h hr hm hl
                  obtain ⟨hright, hcheckRight⟩ := h hm hs hr'
                  exact ⟨.trans hleft hright, verify_trans (sorted r hr) (sorted s hs)
                    hcheckLeft hcheckRight⟩

private abbrev HasEntry (entry : Table) (r s : CubeTerm) : Prop :=
  (entry r s).isSome = true

private theorem via_hasEntry (entry : Table) (m r s : CubeTerm) :
    HasEntry (via entry m) r s ↔
      HasEntry entry r s ∨ (HasEntry entry r m ∧ HasEntry entry m s) := by
  cases h : entry r s with
  | some c => simp [HasEntry, via, h]
  | none => cases hl : entry r m <;> cases hr : entry m s <;> simp [HasEntry, via, h, hl, hr]

/-- Presence of entries is transitive through `k` on the given vertices. -/
private def ClosedAt (vs : List CubeTerm) (entry : Table) (k : CubeTerm) : Prop :=
  ∀ ⦃r s⦄, r ∈ vs → s ∈ vs → HasEntry entry r k → HasEntry entry k s → HasEntry entry r s

private theorem close_keeps {vs : List CubeTerm} (pivots : List CubeTerm) {initial : Matrix}
    {r s : CubeTerm} (hr : r ∈ vs) (hs : s ∈ vs) (h : HasEntry (lookup vs initial) r s) :
    HasEntry (lookup vs (close vs initial pivots)) r s := by
  induction pivots generalizing initial with
  | nil => exact h
  | cons m ms ih =>
      apply ih
      change HasEntry (lookup vs (cache vs (via (lookup vs initial) m))) r s
      simpa only [HasEntry, cache_apply _ hr hs] using (via_hasEntry (lookup vs initial) m r s).mpr (.inl h)

private theorem pivot_preserves_closed {vs : List CubeTerm} {entry : Table} {m k : CubeTerm}
    (hm : m ∈ vs) (hk : k ∈ vs) (h : ClosedAt vs entry k) :
    ClosedAt vs (lookup vs (cache vs (via entry m))) k := by
  intro r s hr hs hl hr'
  simp only [HasEntry, cache_apply _ hr hk, cache_apply _ hk hs] at hl hr'
  simp only [HasEntry, cache_apply _ hr hs]
  apply (via_hasEntry entry m r s).mpr
  rcases (via_hasEntry entry m r k).mp hl with (h₁ | ⟨h₁, h₂⟩) <;>
    rcases (via_hasEntry entry m k s).mp hr' with (h₃ | ⟨h₃, h₄⟩)
  · exact .inl (h hr hs h₁ h₃)
  · exact .inr ⟨h hr hm h₁ h₃, h₄⟩
  · exact .inr ⟨h₁, h hm hs h₂ h₃⟩
  · exact .inr ⟨h₁, h₄⟩

private theorem pivot_closes {vs : List CubeTerm} {entry : Table} {m : CubeTerm} (hm : m ∈ vs) :
    ClosedAt vs (lookup vs (cache vs (via entry m))) m := by
  intro r s hr hs hl hr'
  simp only [HasEntry, cache_apply _ hr hm, cache_apply _ hm hs] at hl hr'
  simp only [HasEntry, cache_apply _ hr hs]
  have hleft : HasEntry entry r m := by
    rcases (via_hasEntry entry m r m).mp hl with (h | ⟨h, _⟩) <;> exact h
  have hright : HasEntry entry m s := by
    rcases (via_hasEntry entry m m s).mp hr' with (h | ⟨_, h⟩) <;> exact h
  exact (via_hasEntry entry m r s).mpr (.inr ⟨hleft, hright⟩)

private theorem close_closed {vs : List CubeTerm} {initial : Matrix} (pivots : List CubeTerm)
    (hp : ∀ m ∈ pivots, m ∈ vs) {k : CubeTerm} (hk : k ∈ vs)
    (h : k ∈ pivots ∨ ClosedAt vs (lookup vs initial) k) :
    ClosedAt vs (lookup vs (close vs initial pivots)) k := by
  induction pivots generalizing initial with
  | nil => exact h.resolve_left (by simp)
  | cons m ms ih =>
      have hm := hp m (by simp)
      apply ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
      rcases h with (hmem | hclosed)
      · rcases List.mem_cons.mp hmem with (rfl | htail)
        · exact .inr (pivot_closes hm)
        · exact .inl htail
      · exact .inr (pivot_preserves_closed hm hk hclosed)

private theorem close_complete {Φ : TopeCtx} {vs : List CubeTerm} {r s : CubeTerm}
    (h : Reachable Φ vs r s) : HasEntry (lookup vs (close vs (cache vs (direct Φ)) vs)) r s := by
  induction h with
  | edge hr hs h =>
      apply close_keeps vs hr hs
      simpa only [HasEntry, cache_apply _ hr hs] using direct_complete h
  | trans h₁ h₂ ih₁ ih₂ =>
      exact close_closed vs (fun _ h => h) h₁.endpoints.2 (.inl h₁.endpoints.2)
        h₁.endpoints.1 h₂.endpoints.2 ih₁ ih₂

/-- Return a certificate for a reachable, well-sorted interval inequality. -/
def search (Ξ : CubeCtx) (Φ : TopeCtx) (goal : Tope) : Option TopeCert :=
  match goal with
  | .le r s =>
      if Φ.all (Tope.checkScope Ξ) && goal.checkScope Ξ then
        let vs := vertices Φ r s
        lookup vs (close vs (cache vs (direct Φ)) vs) r s
      else none
  | _ => none

/-- Each returned certificate follows the graph and passes the existing verifier. -/
theorem search_sound {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm} {c : TopeCert}
    (h : search Ξ Φ (.le r s) = some c) :
    Reachable Φ (vertices Φ r s) r s ∧ verifyTopeCert Ξ Φ c (.le r s) = true := by
  simp only [search] at h
  split at h
  · next hscope =>
      simp only [Bool.and_eq_true] at hscope
      have sorted := fun v hv => vertex_sorted hscope.1 hscope.2 (v := v) hv
      exact close_sound sorted (vertices Φ r s) (fun _ hv => hv)
        (by
          intro a b d hr hs hc
          rw [cache_apply _ hr hs] at hc
          obtain ⟨he, hv⟩ := direct_sound hscope.1 (sorted a hr) (sorted b hs) hc
          exact ⟨.edge hr hs he, hv⟩)
        (left_mem Φ r s) (right_mem Φ r s) h
  · contradiction

/-- A reachable inequality in a well-sorted input has a computed certificate. -/
theorem search_complete {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hgoal : (Tope.le r s).checkScope Ξ = true)
    (h : Reachable Φ (vertices Φ r s) r s) : ∃ c, search Ξ Φ (.le r s) = some c := by
  apply Option.isSome_iff_exists.mp
  simpa only [search, hΦ, hgoal, Bool.and_self, ite_true] using close_complete h

/-- For well-sorted inequalities, search fails exactly when no graph derivation exists. -/
theorem search_none_iff {Ξ : CubeCtx} {Φ : TopeCtx} {r s : CubeTerm}
    (hΦ : Φ.all (Tope.checkScope Ξ) = true) (hgoal : (Tope.le r s).checkScope Ξ = true) :
    search Ξ Φ (.le r s) = none ↔ ¬ Reachable Φ (vertices Φ r s) r s := by
  constructor
  · intro hn h
    obtain ⟨c, hc⟩ := search_complete hΦ hgoal h
    simp [hn] at hc
  · intro h
    cases hc : search Ξ Φ (.le r s) with
    | none => rfl
    | some c => exact (h (search_sound hc).1).elim

/-- The generic replay guarantee for a returned certificate. -/
theorem search_verify {Ξ : CubeCtx} {Φ : TopeCtx} {goal : Tope} {c : TopeCert}
    (h : search Ξ Φ goal = some c) : verifyTopeCert Ξ Φ c goal = true := by
  cases goal <;> first | exact (search_sound h).2 | contradiction

/-- Successful search entails its input goal in the existing tope calculus. -/
theorem search_entails {Ξ : CubeCtx} {Φ : TopeCtx} {goal : Tope} {c : TopeCert}
    (h : search Ξ Φ goal = some c) : TopeEntails Ξ Φ goal :=
  verifyTopeCert_sound (search_verify h)

/-- Successful search certifies sorting of the original assumptions and query. -/
theorem search_sorted {Ξ : CubeCtx} {Φ : TopeCtx} {goal : Tope} {c : TopeCert}
    (h : search Ξ Φ goal = some c) : (∀ φ ∈ Φ, φ.checkScope Ξ = true) ∧ goal.checkScope Ξ = true :=
  verifyTopeCert_sorted (search_verify h)

/-- Reindex the returned evidence along any well-typed cube substitution. -/
theorem search_subst {Ξ' Ξ : CubeCtx} (σ : CubeSubst Ξ' Ξ)
    {Φ : TopeCtx} {goal : Tope} {c : TopeCert} (h : search Ξ Φ goal = some c) :
    verifyTopeCert Ξ' (TopeCtx.subst σ Φ) (c.subst σ) (goal.subst σ) = true :=
  verifyTopeCert_subst σ (search_verify h)

section Tests

private def chainCtx : CubeCtx := [.interval, .interval, .interval, .interval]

private def chain : TopeCtx :=
  [.top, .le (.var 2) (.var 3), .eq (.var 0) (.var 0),
    .le (.var 1) (.var 2), .le (.var 0) (.var 1), .le (.var 2) (.var 3)]

private def chainGoal : Tope := .le (.var 0) (.var 3)

private def chainCert : TopeCert :=
  .leTrans (.var 1) (.assume 4) (.leTrans (.var 2) (.assume 3) (.assume 1))

#guard search chainCtx chain chainGoal = some chainCert

private theorem chain_reachable :
    Reachable chain (vertices chain (.var 0) (.var 3)) (.var 0) (.var 3) := by
  have h₀ : CubeTerm.var 0 ∈ vertices chain (.var 0) (.var 3) := left_mem _ _ _
  have h₁ : CubeTerm.var 1 ∈ vertices chain (.var 0) (.var 3) := by
    simp [vertices, chain, orderEndpoints]
  have h₂ : CubeTerm.var 2 ∈ vertices chain (.var 0) (.var 3) := by
    simp [vertices, chain, orderEndpoints]
  have h₃ : CubeTerm.var 3 ∈ vertices chain (.var 0) (.var 3) := right_mem _ _ _
  exact .trans (.edge h₀ h₁ (.assume 4 rfl))
    (.trans (.edge h₁ h₂ (.assume 3 rfl)) (.edge h₂ h₃ (.assume 1 rfl)))

private theorem chain_search : ∃ c, search chainCtx chain chainGoal = some c :=
  search_complete rfl rfl chain_reachable

example : verifyTopeCert chainCtx chain chainCert chainGoal = true := by rfl

example : TopeEntails chainCtx chain chainGoal := by
  obtain ⟨_, h⟩ := chain_search
  exact search_entails h

private def pullbackCtx : CubeCtx := [.prod .interval .interval, .interval, .interval]

private def chainSubst : CubeSubst pullbackCtx chainCtx :=
  CubeSubst.cons (.fst (.var (i := 0) rfl)) <|
    CubeSubst.cons (.snd (.var (i := 0) rfl)) <|
      CubeSubst.cons (.var (i := 1) rfl) <|
        CubeSubst.cons (.var (i := 2) rfl) (CubeSubst.empty _)

example : ∃ c, search chainCtx chain chainGoal = some c ∧
    verifyTopeCert pullbackCtx (TopeCtx.subst chainSubst chain)
      (c.subst chainSubst) (.le (.fst (.var 0)) (.var 2)) = true := by
  obtain ⟨c, h⟩ := chain_search
  exact ⟨c, h, search_subst chainSubst h⟩

#guard (search chainCtx chain chainGoal).map (fun c =>
  verifyTopeCert pullbackCtx (TopeCtx.subst chainSubst chain)
    (c.subst chainSubst) (.le (.fst (.var 0)) (.var 2))) = some true

#guard search chainCtx chain (.le (.var 1) (.var 1)) = some .leRefl
#guard search chainCtx chain (.le .zero (.var 1)) = some .leZero
#guard search chainCtx chain (.le (.var 1) .one) = some .leOne

#guard search chainCtx chain (.le (.var 3) (.var 0)) = none
#guard search chainCtx [.le (.var 0) (.var 1), .le (.var 2) (.var 3)] chainGoal = none

-- Well-sorted non-order assumptions do not contribute edges.
#guard search chainCtx [.conj chainGoal .top, .disj chainGoal chainGoal, .bot] chainGoal = none

example : TopeEntails chainCtx [.conj chainGoal .top, .disj chainGoal chainGoal, .bot] chainGoal :=
  .botElim (.assume (by simp))

#guard search chainCtx chain (.eq (.var 0) (.var 0)) = none

-- Context sorting still checks ignored assumptions and unused order edges.
#guard search chainCtx (.eq (.var 5) (.var 5) :: chain) chainGoal = none
#guard search chainCtx (.le (.var 5) (.var 1) :: chain) chainGoal = none
#guard search chainCtx chain (.le .zero (.var 4)) = none
#guard search [.unit] [] (.le .zero (.var 0)) = none

end Tests

end RzkCore.IntervalOrderSearch
