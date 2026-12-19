import RzkCore.C1.Verify

/-!
# The written occurrence footprint of explicit C1 replay

Specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, K §9, X §6 and L §1.
The report follows the written #1667 tree. It retains all validity, annotation,
conversion and evidence rows, with their ordered premises. Derived lookup and
forced insertion have their written inputs and outputs here. Their internal
Lean derivations have no separate occurrence addresses in this grammar.

For each presented block, open uses of ordinary variables are closed under the
declaration types in their original prefixes. The interface retains the entire
block, its standing validity and all shape data. This implements support
accounting in the full interface. Renumbering and rebuilding thinned proofs,
and expansion of the derived rules to primitive proof trees, are separate tasks.
-/

namespace RzkCore.C1.Footprint

open Judgment Verify

/-- The path to a node, starting with its index among the roots. -/
abbrev Address := List Nat

/-- Every rule parameter is retained, including data indexed by the premises. -/
structure Occurrence where
  address : Address
  goal : Goal
  premises : List Goal
  rule : Rule premises goal

/-- Independent positional view of a single written occurrence. -/
def occurrenceAt (basePath : Address) (slot : Nat) :
    Forest goals → Address → Option Occurrence
  | .nil, _ => none
  | .cons (goal := goal) (premises := premises) rule children rest, head :: tail =>
    if head = slot then
      match tail with
      | [] => some ⟨basePath ++ [slot], goal, premises, rule⟩
      | _ :: _ => occurrenceAt (basePath ++ [slot]) 0 children tail
    else
      occurrenceAt basePath (slot + 1) rest (head :: tail)
  | .cons _ _ _, [] => none

/-- Traverse ordered premises before their rule, retaining every written occurrence. -/
def occurrences (basePath : Address) (slot : Nat) : Forest goals → List Occurrence
  | .nil => []
  | .cons (goal := goal) (premises := premises) rule children rest =>
    let address := basePath ++ [slot]
    occurrences address 0 children ++
      ⟨address, goal, premises, rule⟩ :: occurrences basePath (slot + 1) rest

/-- The ordered premise report is the initial segment of each node's subtree,
followed by its rule and then the following siblings. -/
theorem occurrences_cons (rule : Rule premises goal) (children : Forest premises)
    (rest : Forest goals) (basePath : Address) (slot : Nat) :
    occurrences basePath slot (.cons rule children rest) =
      occurrences (basePath ++ [slot]) 0 children ++
        ⟨basePath ++ [slot], goal, premises, rule⟩ :: occurrences basePath (slot + 1) rest :=
  rfl

/-- Every reported sibling starts at or after the supplied starting slot. -/
private theorem occurrences_address {proof : Forest goals} {node : Occurrence}
    (member : node ∈ occurrences basePath slot proof) :
    ∃ head tail, slot ≤ head ∧ node.address = basePath ++ head :: tail := by
  induction proof generalizing basePath slot with
  | nil => simp [occurrences] at member
  | cons rule children rest childIH restIH =>
    simp only [occurrences, List.mem_cons, List.mem_append] at member
    rcases member with child | rfl | sibling
    · obtain ⟨head, tail, _, address⟩ := childIH child
      exact ⟨slot, head :: tail, Nat.le_refl _, by simpa using address⟩
    · exact ⟨slot, [], Nat.le_refl _, rfl⟩
    · obtain ⟨head, tail, le, address⟩ := restIH sibling
      exact ⟨head, tail, Nat.le_trans (Nat.le_succ _) le, address⟩

/-- The traversal reports exactly the node at each address, including its rule
and ordered premise judgments. The list retains occurrences at distinct addresses. -/
theorem occurrenceAt_eq_some_iff (proof : Forest goals) (location : Address)
    (node : Occurrence) (basePath : Address) (slot : Nat) :
    occurrenceAt basePath slot proof location = some node ↔
      node ∈ occurrences basePath slot proof ∧ node.address = basePath ++ location := by
  induction proof generalizing basePath slot location with
  | nil => simp [occurrenceAt, occurrences]
  | @cons premises goal goals rule children rest childIH restIH =>
    let root : Occurrence := ⟨basePath ++ [slot], goal, premises, rule⟩
    have childrenAddress (member : node ∈ occurrences (basePath ++ [slot]) 0 children) :
        ∃ head tail, node.address = basePath ++ slot :: head :: tail := by
      obtain ⟨head, tail, _, address⟩ := occurrences_address member
      exact ⟨head, tail, by simpa using address⟩
    have siblingsAddress (member : node ∈ occurrences basePath (slot + 1) rest) :
        ∃ head tail, slot < head ∧ node.address = basePath ++ head :: tail :=
      occurrences_address member
    have unfoldMembers : node ∈ occurrences basePath slot (.cons rule children rest) ↔
        node = root ∨ node ∈ occurrences (basePath ++ [slot]) 0 children ∨
          node ∈ occurrences basePath (slot + 1) rest := by
      simp [occurrences, root, or_left_comm]
    rw [unfoldMembers]
    cases location with
    | nil =>
      simp only [occurrenceAt, reduceCtorEq, false_iff]
      rintro ⟨rfl | hc | hr, address⟩
      · simp [root] at address
      · obtain ⟨_, _, h⟩ := childrenAddress hc
        simp [h] at address
      · obtain ⟨_, _, _, h⟩ := siblingsAddress hr
        simp [h] at address
    | cons head tail =>
      by_cases eq : head = slot
      · subst head
        have noSibling (address : node.address = basePath ++ slot :: tail)
            (member : node ∈ occurrences basePath (slot + 1) rest) : False := by
          obtain ⟨head, _, lt, other⟩ := siblingsAddress member
          have same := List.append_cancel_left (address.symm.trans other)
          cases same
          exact Nat.lt_irrefl _ lt
        cases tail with
        | nil =>
          simp only [occurrenceAt, ite_true, eq_self, Option.some.injEq]
          constructor
          · intro h
            change root = node at h
            subst node
            exact ⟨Or.inl rfl, rfl⟩
          · rintro ⟨h | hc | hr, address⟩
            · exact h.symm
            · obtain ⟨_, _, h⟩ := childrenAddress hc
              simp [h] at address
            · exact (noSibling address hr).elim
        | cons first below =>
          simp only [occurrenceAt, ite_true, eq_self, childIH, List.append_assoc, List.singleton_append]
          constructor
          · rintro ⟨hc, address⟩
            exact ⟨Or.inr (Or.inl hc), address⟩
          · rintro ⟨h | hc | hr, address⟩
            · subst node
              simp [root] at address
            · exact ⟨hc, address⟩
            · exact (noSibling address hr).elim
      · simp only [occurrenceAt, ite_eq_right eq, restIH]
        constructor
        · rintro ⟨hr, address⟩
          exact ⟨Or.inr (Or.inr hr), address⟩
        · rintro ⟨h | hc | hr, address⟩
          · subst node
            exact (eq ((List.cons.inj (List.append_cancel_left address)).1.symm)).elim
          · obtain ⟨_, _, hcAddress⟩ := childrenAddress hc
            exact (eq ((List.cons.inj
              (List.append_cancel_left (address.symm.trans hcAddress))).1)).elim
          · exact ⟨hr, address⟩

/-- Every occurrence is counted once, even when two premises reuse the same proof. -/
theorem occurrences_nodup (proof : Forest goals) (basePath : Address) (slot : Nat) :
    ((occurrences basePath slot proof).map Occurrence.address).Nodup := by
  induction proof generalizing basePath slot with
  | nil => simp [occurrences]
  | cons rule children rest childIH restIH =>
    rw [occurrences_cons, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
    refine ⟨childIH _ _, ⟨?_, restIH _ _⟩, ?_⟩
    · intro h
      obtain ⟨sibling, hs, e⟩ := List.mem_map.mp h
      obtain ⟨i, tail, ge, he⟩ := occurrences_address hs
      have eq := List.append_cancel_left (he.symm.trans e)
      have first := (List.cons.inj eq).1
      omega
    · intro a ha b hb
      obtain ⟨child, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, tail, _, he⟩ := occurrences_address hc
      rw [he, List.append_assoc]
      rcases List.mem_cons.mp hb with rfl | hs
      · intro e
        have eq := List.append_cancel_left e
        cases eq
      · obtain ⟨sibling, hsib, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, suffix, ge, heq⟩ := occurrences_address hsib
        rw [heq]
        intro e
        have first := (List.cons.inj (List.append_cancel_left e)).1
        omega

/-- Height of the written proof tree, measured in rule nodes along a branch. -/
def treeHeight : Forest goals → Nat
  | .nil => 0
  | .cons _ children rest => max (treeHeight children + 1) (treeHeight rest)

/-- Each reported address has depth bounded by the structural height. -/
theorem address_length_le_treeHeight (proof : Forest goals) (basePath : Address)
    (slot : Nat) (node : Occurrence) (member : node ∈ occurrences basePath slot proof) :
    node.address.length ≤ basePath.length + treeHeight proof := by
  induction proof generalizing basePath slot with
  | nil => simp [occurrences] at member
  | cons rule children rest childIH restIH =>
    simp only [occurrences, List.mem_append, List.mem_cons] at member
    rw [treeHeight]
    rcases member with child | rfl | sibling
    · have bound := childIH _ 0 child
      simp only [List.length_append, List.length_singleton] at bound
      exact Nat.le_trans (by omega) (Nat.add_le_add_left (Nat.le_max_left _ _) _)
    · simp only [List.length_append, List.length_singleton]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.le_max_left _ _)) _
    · exact Nat.le_trans (restIH _ _ sibling)
        (Nat.add_le_add_left (Nat.le_max_right _ _) _)

/-- Origin in one syntax presentation. Reverse syntax-field paths identify
bound declarations locally. Ambient indices are relative to its exact block. -/
inductive Origin (n : Nat) where
  | ambient (position : Fin n)
  | binder (address : Address)
  deriving DecidableEq

/-- Each lexical level is split into the fixed ambient prefix and freshly
introduced binders. Locked syntax uses the parent map only for opening. -/
private inductive Names (n : Nat) : Scope mode → Type where
  | root (names : Fin terms → Origin n) : Names n (.root shapes terms)
  | locked (parentNames : Names n parent) (names : Fin terms → Origin n) :
      Names n (.locked parent letter shapes terms)

private def Names.get : Names n scope → Fin scope.terms → Origin n
  | .root names | .locked _ names => names

private def Names.bind (names : Names n scope) (atBinder : Address) : Names n scope.bind :=
  match names with
  | .root entries => .root (Fin.lastCases (.binder atBinder) entries)
  | .locked parent entries => .locked parent (Fin.lastCases (.binder atBinder) entries)

private def Names.child {scope : Scope mode} (names : Names n scope) (letter : Lock mode target) :
    Names n (scope.freshChild letter) :=
  .locked names Fin.elim0

private def Names.shapes (names : Names n (scope : Scope .directed)) (arity : Nat) :
    Names n (scope.extendShapes arity) :=
  match names with
  | .root (shapes := .directed _) entries => .root entries
  | .locked (shapes := .directed _) parent entries => .locked parent entries

private def rootNames : Names n (root k n) := .root Origin.ambient

/-- C1 replay has a fixed signature. These are its primitive symbol occurrences. -/
inductive Symbol where
  | unit | star | marked | line | family
  deriving DecidableEq, Repr

structure Fields (n : Nat) where
  levels : List Nat := []
  variables : List (Origin n) := []
  symbols : List Symbol := []

private def Fields.append (a b : Fields n) : Fields n :=
  ⟨a.levels ++ b.levels, a.variables ++ b.variables, a.symbols ++ b.symbols⟩

local infixr:65 " ++ᶠ " => Fields.append

private def withLevel (level : Nat) (fields : Fields n) : Fields n :=
  { fields with levels := level :: fields.levels }

mutual

private def inspectType : {mode : Mode} → {scope : Scope mode} → {level : Nat} →
    Ty IntervalExpr Tope scope level → Names n scope → Address → Fields n
  | _, _, _, .unit, _, _ => ⟨[0], [], [.unit]⟩
  | _, _, _, .marked, _, _ => ⟨[0], [], [.marked]⟩
  | _, _, _, .family t, names, path =>
    ⟨[0], [], [.family]⟩ ++ᶠ inspectTerm t names (0 :: path)
  | _, _, _, .pi (domainLevel := a) (bodyLevel := b) binder, names, path
  | _, _, _, .sigma (domainLevel := a) (bodyLevel := b) binder, names, path =>
    withLevel (max a b) (inspectBinder binder names (0 :: path))
  | _, _, level, .identity A t u, names, path =>
    withLevel level (inspectType A names (0 :: path) ++ᶠ
      inspectTerm t names (1 :: path) ++ᶠ inspectTerm u names (2 :: path))
  | _, _, level, .modal letter A, names, path =>
    withLevel level (inspectType A (names.child letter) (0 :: path))
  | _, _, _, .universe level, _, _ => ⟨[level + 1, level], [], []⟩
  | _, _, level, .el _ t, names, path =>
    withLevel (level + 1) (withLevel level (inspectTerm t names (0 :: path)))
  | _, _, _, .lift (level := level) A, names, path =>
    withLevel (level + 1) (inspectType A names (0 :: path))
  | _, _, level, .extension E, names, path =>
    withLevel level (inspectLabel E names (0 :: path))

private def inspectBinder : {mode : Mode} → {scope : Scope mode} →
    Binder IntervalExpr Tope scope a b → Names n scope → Address → Fields n
  | _, _, .mk A B, names, path =>
    inspectType A names (0 :: path) ++ᶠ inspectType B (names.bind path) (1 :: path)

private def inspectTerm : {mode : Mode} → {scope : Scope mode} →
    Tm IntervalExpr Tope scope → Names n scope → Address → Fields n
  | _, _, .var index, names, _ => { variables := [names.get index] }
  | _, _, .star, _, _ => { symbols := [.star] }
  | _, _, .line _, _, _ => { symbols := [.line] }
  | _, _, .lam b t, names, path =>
    inspectBinder b names path ++ᶠ inspectTerm t (names.bind path) (2 :: path)
  | _, _, .app b t u, names, path | _, _, .pair b t u, names, path =>
    inspectBinder b names path ++ᶠ inspectTerm t names (2 :: path) ++ᶠ inspectTerm u names (3 :: path)
  | _, _, .fst b t, names, path | _, _, .snd b t, names, path =>
    inspectBinder b names path ++ᶠ inspectTerm t names (2 :: path)
  | _, _, .refl A t, names, path =>
    inspectType A names (0 :: path) ++ᶠ inspectTerm t names (1 :: path)
  | _, _, .j A t B r u p, names, path =>
    inspectType A names (0 :: path) ++ᶠ inspectTerm t names (1 :: path) ++ᶠ
    inspectType B ((names.bind path).bind (2 :: path)) (3 :: path) ++ᶠ
    inspectTerm r names (4 :: path) ++ᶠ inspectTerm u names (5 :: path) ++ᶠ
    inspectTerm p names (6 :: path)
  | _, _, .box letter A t, names, path =>
    inspectType A (names.child letter) (0 :: path) ++ᶠ
    inspectTerm t (names.child letter) (1 :: path)
  | _, _, .openBox letter A t, .locked parent _, path =>
    inspectType A (parent.child letter) (0 :: path) ++ᶠ inspectTerm t parent (1 :: path)
  | _, _, .quote (level := level) A, names, path =>
    withLevel (level + 1) (inspectType A names (0 :: path))
  | _, _, .up (level := level) A t, names, path | _, _, .down (level := level) A t, names, path =>
    withLevel (level + 1) (inspectType A names (0 :: path) ++ᶠ inspectTerm t names (1 :: path))
  | _, _, .abs E t, names, path =>
    inspectLabel E names (0 :: path) ++ᶠ inspectTerm t (names.shapes _) (1 :: path)
  | _, _, .eval E t _, names, path =>
    inspectLabel E names (0 :: path) ++ᶠ inspectTerm t names (1 :: path)

private def inspectLabel : {scope : Scope .directed} → {arity level : Nat} →
    Extension IntervalExpr Tope scope arity level → Names n scope → Address → Fields n
  | _, _, _, .mk arity _ A patches tag, names, path =>
    let inside := names.shapes arity
    inspectType A inside (0 :: path) ++ᶠ inspectPatches patches inside (1 :: path) ++ᶠ
      inspectMark tag inside (2 :: path)

private def inspectPatches : {scope : Scope .directed} → Patches IntervalExpr Tope scope →
    Names n scope → Address → Fields n
  | _, .nil, _, _ => {}
  | _, .cons _ t tail, names, path =>
    inspectTerm t names (0 :: path) ++ᶠ inspectPatches tail names (1 :: path)

private def inspectMark : {scope : Scope .directed} → Tag IntervalExpr Tope scope →
    Names n scope → Address → Fields n
  | _, .plain, _, _ => {}
  | _, .fixed t, names, path | _, .moving t, names, path =>
    inspectTerm t (names.bind path) (0 :: path)

end

private def Fields.freePositions (fields : Fields n) : List (Fin n) :=
  fields.variables.filterMap fun
    | .ambient i => some i
    | .binder _ => none

/-- Direct ordinary dependencies of a declaration type, in its own prefix. -/
def typeDependencies (A : TypeAt k n level) : List (Fin n) :=
  (inspectType A rootNames []).freePositions

private abbrev Entries (k n : Nat) := Telescope IntervalExpr Tope (root k 0) n

private def telescopeLevels : Entries k n → List Nat
  | .nil => []
  | .snoc earlier A => telescopeLevels earlier ++ (inspectType A rootNames []).levels

private def declarationDependencies (entries : Entries k n) (i : Fin n) : List (Fin i.val) :=
  typeDependencies (entries.lookupPrefix i).type

/-- Descend in declaration order from the largest retained position. Every new
dependency is in the earlier prefix, so a single sweep reaches closure. -/
def closeSupport : {n : Nat} → Telescope IntervalExpr Tope (root k 0) n → List Nat → List Nat
  | _, .nil, seeds => seeds
  | _, .snoc (terms := previous) earlier A, seeds =>
    if previous ∈ seeds then
      closeSupport earlier ((typeDependencies A).map Fin.val ++ seeds)
    else
      closeSupport earlier seeds

theorem closeSupport_includes (entries : Telescope IntervalExpr Tope (root k 0) n)
    (seeds : List Nat) :
    ∀ {i}, i ∈ seeds → i ∈ closeSupport entries seeds := by
  induction entries generalizing seeds with
  | nil => exact fun h => h
  | @snoc previous level earlier A ih =>
    intro i used
    simp only [closeSupport]
    split
    · exact ih _ (List.mem_append_right _ used)
    · exact ih _ used

private theorem closeSupport_above (entries : Entries k n) (seeds : List Nat)
    (i : Nat) (bound : n ≤ i) : i ∈ closeSupport entries seeds ↔ i ∈ seeds := by
  induction entries generalizing seeds with
  | nil => rfl
  | @snoc previous level earlier A ih =>
    have earlierBound := Nat.le_trans (Nat.le_succ previous) bound
    simp only [closeSupport]
    split
    · rw [ih _ earlierBound, List.mem_append]
      constructor
      · rintro (extra | used)
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp extra
          exact (Nat.not_lt_of_ge earlierBound j.isLt).elim
        · exact used
      · exact Or.inr
    · exact ih _ earlierBound

/-- Closure uses the actual earlier telescope of the input, via its dependent
prefix lookup. The premise ranges only over positions extracted in this frame. -/
theorem closeSupport_closed (entries : Telescope IntervalExpr Tope (root k 0) n)
    (seeds : List Nat) (i : Fin n) (used : i.val ∈ closeSupport entries seeds)
    {j : Fin i.val} (dependency : j ∈ typeDependencies (entries.lookupPrefix i).type) :
    j.val ∈ closeSupport entries seeds := by
  change j ∈ declarationDependencies entries i at dependency
  induction entries generalizing seeds with
  | nil => exact Fin.elim0 i
  | @snoc previous level earlier A ih =>
    revert used j
    refine Fin.lastCases ?_ (fun p => ?_) i
    · intro used j dependency
      have selected : previous ∈ seeds := by
        by_cases absent : previous ∈ seeds
        · exact absent
        · exact False.elim (absent ((closeSupport_above earlier _ _ (Nat.le_refl _)).mp
            (by simpa [closeSupport, absent] using used)))
      rw [closeSupport, ite_eq_left selected]
      apply closeSupport_includes
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨j, by
        unfold declarationDependencies at dependency
        rw [Telescope.lookupPrefix_snoc_last earlier A] at dependency
        exact dependency, rfl⟩
    · intro used j dependency
      have direct : j ∈ declarationDependencies earlier p := by
        unfold declarationDependencies at dependency ⊢
        rw [Telescope.lookupPrefix_snoc_castSucc earlier A p] at dependency
        exact dependency
      by_cases selected : previous ∈ seeds
      · simp only [closeSupport, ite_eq_left selected] at used ⊢
        exact ih _ _ used direct
      · simp only [closeSupport, ite_eq_right selected] at used ⊢
        exact ih _ _ used direct

/-- A single scope presentation within a node. A use is resolved within this
presentation, with ambient positions all referring to this exact block and
bound variables referring to lexical addresses in its syntax fields. A
context-free evidence row keeps its syntax but has no telescope of its own. -/
structure ScopedFields where
  coords : Nat
  terms : Nat
  block : Option (Block coords terms)
  fields : Fields terms

/-- Actual open seeds, with standing context validity excluded. -/
def ScopedFields.seeds (scope : ScopedFields) : List Nat :=
  scope.fields.freePositions.map Fin.val

/-- Actual open seeds closed under preceding declaration types where a block
is supplied. Detached evidence has raw positions and no declaration lookup. -/
def ScopedFields.support (scope : ScopedFields) : List Nat :=
  match scope.block with
  | none => scope.seeds
  | some Γ => closeSupport Γ.telescope scope.seeds

/-- A declaration use always has an origin in its own presentation. Its type is
available in the original prefix with the original guard separate in `scope.block`. -/
def ScopedFields.lookupOrigin (scope : ScopedFields) (i : Fin scope.terms) :
    Option (Declaration IntervalExpr Tope (root scope.coords i.val)) :=
  scope.block.map fun Γ => Γ.telescope.lookupPrefix i

theorem ScopedFields.seeds_in_support (scope : ScopedFields) {i : Nat}
    (seed : i ∈ scope.seeds) : i ∈ scope.support := by
  unfold support
  split
  · exact seed
  · exact closeSupport_includes _ _ seed

theorem ScopedFields.support_closed (scope : ScopedFields) {Γ : Block scope.coords scope.terms}
    (block : scope.block = some Γ) (i : Fin scope.terms) (used : i.val ∈ scope.support)
    {j : Fin i.val} (dependency : j ∈ typeDependencies (Γ.telescope.lookupPrefix i).type) :
    j.val ∈ scope.support := by
  simp only [support, block] at used ⊢
  exact closeSupport_closed _ _ i used dependency

private def inBlock (Γ : Block k n) (fields : Fields n) : ScopedFields :=
  ⟨k, n, some Γ, fields⟩

private def detached (k : Nat) (fields : Fields n) : ScopedFields :=
  ⟨k, n, none, fields⟩

private def termFields (t : Term k n) (field : Nat) := inspectTerm t rootNames [field]
private def typeFields (A : TypeAt k n level) (field : Nat) := inspectType A rootNames [field]
private def patchFields (lst : PatchList k n) (field : Nat) := inspectPatches lst rootNames [field]

private def goalFields : Goal → List ScopedFields
  | .valid Γ => [inBlock Γ {}]
  | .form Γ A => [inBlock Γ (typeFields A 0)]
  | .typing Γ t A => [inBlock Γ (termFields t 0 ++ᶠ typeFields A 1)]
  | .typeEq Γ A B => [inBlock Γ (typeFields A 0 ++ᶠ typeFields B 1)]
  | .termEq Γ t u A =>
    [inBlock Γ (termFields t 0 ++ᶠ termFields u 1 ++ᶠ typeFields A 2)]
  | .safe Γ subject => [inBlock Γ (termFields subject 0)]
  | .agreements Γ body B patches =>
    [inBlock Γ (termFields body 0 ++ᶠ typeFields B 1 ++ᶠ patchFields patches 2)]
  | .markIntro Γ arity ψ tag body =>
    [inBlock (Γ.domain arity ψ) (inspectMark tag rootNames [0] ++ᶠ termFields body 1)]
  | .mark Γ A tag =>
    [inBlock Γ (typeFields A 0 ++ᶠ inspectMark tag rootNames [1])]
  | .patchTypes Γ A lst | .overlaps Γ A lst =>
    [inBlock Γ (typeFields A 0 ++ᶠ patchFields lst 1)]
  | .overlapRow Γ A _ t lst =>
    [inBlock Γ (typeFields A 0 ++ᶠ termFields t 1 ++ᶠ patchFields lst 2)]
  | .patchAt (k := k) lst _ _ t =>
    [detached k (patchFields lst 0 ++ᶠ termFields t 1)]
  | .entails _ _ | .index _ _ => []
  | .termLiteral (k := k) annotation t =>
    [detached k (termFields annotation.term 0 ++ᶠ termFields t 1)]
  | .typeLiteral (k := k) annotation A =>
    [detached k (typeFields annotation.type 0 ++ᶠ typeFields A 1)]
  | .forced Γ E t _ _ result A =>
    [inBlock Γ (termFields t 0 ++ᶠ inspectLabel E rootNames [1] ++ᶠ
      termFields result.term 2 ++ᶠ typeFields A.type 3)]
  | .forcedInstance Γ E t _ _ result A =>
    [inBlock Γ (termFields t 0 ++ᶠ inspectLabel E rootNames [1] ++ᶠ
      termFields result 2 ++ᶠ typeFields A 3)]
  | .forcedCode (k := k) (n := n) Γ E t _ _ fiberLevel result =>
    -- Inspection precedes replay. Keep the requested level as well as the
    -- actual universe of the code, even if the level check will fail.
    [inBlock Γ (withLevel fiberLevel (termFields t 0 ++ᶠ inspectLabel E rootNames [1] ++ᶠ
      termFields result 2 ++ᶠ typeFields ((.universe 0) : TypeAt k n 1) 3))]

/-- The forced premises for ordered selection and result agreement have no
context indices. At their introducing rule, record the selected patch in the
exact restricted domain and the instantiated syntax in the ambient block. -/
private def premiseScopes : Rule premises goal → List ScopedFields
  | .force (Γ := Γ) (ψ := ψ) (tuple := tuple) (face := face) (value := value) (fiber := fiber) _
  | .forceInstance (Γ := Γ) (ψ := ψ) (tuple := tuple) (face := face) (value := value) (fiber := fiber) _ =>
    [inBlock ((Γ.domain _ ψ).restrict face) (termFields value 0),
      inBlock Γ (termFields (instanceTerm value tuple) 0 ++ᶠ typeFields (instanceType fiber tuple) 1)]
  | .forceCode (Γ := Γ) (ψ := ψ) (tuple := tuple) (face := face) (value := value) _ =>
    [inBlock ((Γ.domain _ ψ).restrict face) (termFields value 0),
      inBlock Γ (termFields (instanceTerm value tuple) 0)]
  | _ => []

/-- The exact scope presentations for this occurrence. Their positions in the
list, paired with the occurrence address, qualify all support positions. -/
def Occurrence.scopes (node : Occurrence) : List ScopedFields :=
  goalFields node.goal ++ premiseScopes node.rule

/-- All written levels in a scope presentation, including the standing
telescope interface. Open uses and standing validity remain separate. -/
def ScopedFields.writtenLevels (scope : ScopedFields) : List Nat :=
  scope.fields.levels ++ (scope.block.toList.flatMap fun Γ => telescopeLevels Γ.telescope)

private def writtenLevels (goals : List Goal) : List Nat :=
  goals.flatMap fun goal => (goalFields goal).flatMap ScopedFields.writtenLevels

private def maxLevel (levels : List Nat) : Nat := levels.foldr max 0

private theorem level_le_maxLevel {levels : List Nat} {level : Nat} (member : level ∈ levels) :
    level ≤ maxLevel levels := by
  induction levels with
  | nil => simp at member
  | cons head tail ih =>
    simp only [maxLevel, List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

structure Report where
  nodes : List Occurrence
  targetLevels : List Nat
  proofLevels : List Nat
  treeHeight : Nat

/-- All validity nodes start standing subtrees, including declaration formation
premises reached as part of a written valid prefix. -/
def Report.standingRoots (report : Report) : List Address :=
  report.nodes.filterMap fun node =>
    match node.goal with
    | .valid _ => some node.address
    | _ => none

/-- The open portion excludes standing validity subtrees. These subtrees stay
in `nodes` and in the certificate level maximum. Support in an open frame
still closes under its checked telescope and keeps that entire interface. -/
def Report.openNodes (report : Report) : List Occurrence :=
  let standing := report.standingRoots
  report.nodes.filter fun node => !(standing.any fun root => root.isPrefixOf node.address)

/-- An ordinary declaration is identified by the root of its proof scope and
its original prefix position. An observer variable is identified by the rule
occurrence that introduced its binder. -/
inductive DeclarationOrigin where
  | root (rootAddress : Address) (position : Nat)
  | observer (markAddress : Address)
  deriving DecidableEq, Repr

private def introducedDeclaration (address : Address) (position : Nat) :
    Rule premises goal → Option DeclarationOrigin
  | .fixed (n := n) | .moving (n := n) =>
    if position == n then some (.observer address) else none
  | .pi (n := n) | .lam (n := n) | .lamEq (n := n) | .piBeta (n := n) =>
    if position == n then some (.root (address ++ [1]) position) else none
  | _ => none

/-- Resolve a position read in a node's scope to its declaration address.
Child 1 introduces a declaration for observer typing, product codomain
formation, and ordinary abstraction bodies for typing, equality or β. Premises-first
order selects the innermost introducing scope at that position. Earlier
declarations retain their original prefix positions. -/
def Report.declarationOrigin (report : Report) (node : Occurrence)
    (position : Nat) : Option DeclarationOrigin :=
  let introduce := report.nodes.findSome? fun candidate => do
    let binder ← introducedDeclaration candidate.address position candidate.rule
    if (candidate.address ++ [1]).isPrefixOf node.address then some binder else none
  match introduce with
  | some binder => some binder
  | none => do
    let root ← report.nodes.find? (fun candidate => candidate.address == node.address.take 1)
    let scope ← root.scopes.head?
    if scope.block.isSome && position < scope.terms then
      some (.root root.address position)
    else
      none

private def Report.supportOf (report : Report) (nodes : List Occurrence) :
    List DeclarationOrigin :=
  nodes.flatMap fun node =>
    node.scopes.flatMap fun scope => scope.support.filterMap (report.declarationOrigin node)

/-- Scope-qualified support of all written proof nodes, including actual uses
in standing validity derivations. Preserve order and repeated uses. -/
def Report.proofSupport (report : Report) : List DeclarationOrigin :=
  report.supportOf report.nodes

/-- Scope-qualified uses of the open portion, closed under declaration types.
Formation witnesses in the retained validity data contribute separately to
`proofSupport`, including any uses found only in their proofs. -/
def Report.openSupport (report : Report) : List DeclarationOrigin :=
  report.supportOf report.openNodes

/-- Every resolved dependency of an extracted use is reported in the full
proof support, in that use's own scope. -/
theorem Report.proofSupport_closed (report : Report) {node : Occurrence}
    (occurrence : node ∈ report.nodes) {scope : ScopedFields} (field : scope ∈ node.scopes)
    {Γ : Block scope.coords scope.terms} (block : scope.block = some Γ) (i : Fin scope.terms)
    (used : i.val ∈ scope.support)
    {j : Fin i.val} (dependency : j ∈ typeDependencies (Γ.telescope.lookupPrefix i).type)
    {origin : DeclarationOrigin} (resolved : report.declarationOrigin node j.val = some origin) :
    origin ∈ report.proofSupport := by
  exact List.mem_flatMap.mpr ⟨node, occurrence, List.mem_flatMap.mpr
    ⟨scope, field, List.mem_filterMap.mpr
      ⟨j.val, scope.support_closed block i used dependency, resolved⟩⟩⟩

/-- All indexed target fields, distinct from the levels of intermediate proof
nodes. The target keeps the whole root block as its written interface. -/
def Report.targetLevel (report : Report) : Nat := maxLevel report.targetLevels

/-- Maximum written level in the supplied certificate, with every premise. -/
def Report.proofLevel (report : Report) : Nat := maxLevel report.proofLevels

theorem Report.le_targetLevel (report : Report) {level : Nat}
    (h : level ∈ report.targetLevels) : level ≤ report.targetLevel :=
  level_le_maxLevel h

theorem Report.le_proofLevel (report : Report) {level : Nat}
    (h : level ∈ report.proofLevels) : level ≤ report.proofLevel :=
  level_le_maxLevel h

/-- Localization L §1 asks for one level above the indexed data, as well as
room for all certificate levels. Classifier and collecting universes are
separate semantic choices. -/
def Report.reserve (report : Report) : Nat := max (report.targetLevel + 1) report.proofLevel

theorem Report.target_lt_reserve (report : Report) : report.targetLevel < report.reserve :=
  Nat.le_max_left _ _

theorem Report.proof_le_reserve (report : Report) : report.proofLevel ≤ report.reserve :=
  Nat.le_max_right _ _

theorem Report.targetLevel_bounded (report : Report) {level : Nat}
    (h : level ∈ report.targetLevels) : level < report.reserve :=
  Nat.lt_of_le_of_lt (report.le_targetLevel h) report.target_lt_reserve

theorem Report.proofLevel_bounded (report : Report) {level : Nat}
    (h : level ∈ report.proofLevels) : level ≤ report.reserve :=
  Nat.le_trans (report.le_proofLevel h) report.proof_le_reserve

/-- Compute the occurrence report of a written forest. Use `audit` to require
successful replay at the supported forcing boundary. -/
def inspect {goals : List Goal} (proof : Forest goals) : Report :=
  let nodes := occurrences [] 0 proof
  ⟨nodes, writtenLevels goals,
    nodes.flatMap (fun node => node.scopes.flatMap ScopedFields.writtenLevels),
    treeHeight proof⟩

theorem inspect_exact (proof : Forest goals) (node : Occurrence) :
    node ∈ (inspect proof).nodes ↔ occurrenceAt [] 0 proof node.address = some node := by
  rw [occurrenceAt_eq_some_iff]
  simp [inspect]

theorem inspect_support_closed (proof : Forest goals) {node : Occurrence}
    (occurrence : node ∈ (inspect proof).nodes) {scope : ScopedFields} (field : scope ∈ node.scopes)
    {Γ : Block scope.coords scope.terms} (block : scope.block = some Γ) (i : Fin scope.terms)
    (used : i.val ∈ scope.support)
    {j : Fin i.val} (dependency : j ∈ typeDependencies (Γ.telescope.lookupPrefix i).type) :
    occurrenceAt [] 0 proof node.address = some node ∧ j.val ∈ scope.support ∧
      scope ∈ node.scopes :=
  ⟨(inspect_exact _ _).mp occurrence, scope.support_closed block i used dependency, field⟩

section

variable {k n arity : Nat} {Γ : Block k n} {E : Label k n arity 0} {s : Term k n}
  {tuple : ShapeTuple k arity} {i : Nat} {result : LiteralTerm k n} {A : LiteralType k n}

/-- Gate the executable report on the existing replay. -/
def audit (proof : Forest [.forced Γ E s tuple i result A]) : Option Report :=
  (verify proof).map fun _ => inspect proof

/-- Successful accounting reports the same forest that replay checked, with
an independent decoration of that exact input. -/
theorem audit_eq_some_iff (proof : Forest [.forced Γ E s tuple i result A]) (report : Report) :
    audit proof = some report ↔
      ∃ decoration : Decorated [.forced Γ E s tuple i result A],
        decoration.erase = proof ∧ report = inspect decoration.erase := by
  cases accepted : verify proof with
  | none =>
    simp only [audit, accepted, Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨decoration, erased, _⟩
    have checked := (verify_iff_decorated proof).mpr ⟨decoration, erased⟩
    simp [accepted] at checked
  | some evidence =>
    obtain ⟨decoration, erased⟩ := (verify_iff_decorated proof).mp (by simp [accepted])
    simp only [audit, accepted, Option.map_some, Option.some.injEq]
    exact ⟨fun h => ⟨decoration, erased, erased ▸ h.symm⟩,
      fun ⟨_, h, h'⟩ => (h' ▸ congrArg inspect h).symm⟩

end

end RzkCore.C1.Footprint
