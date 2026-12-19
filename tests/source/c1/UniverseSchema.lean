import RzkSource.C1.UniverseSchema

/-! #2184. One schema check yields an unbounded family of actual C1 judgments.
All positive judgments below use the kernel. The failure controls distinguish
unsupported symbolic implications from a failing concrete instance. -/

namespace RzkSource.C1.Instance.Schema.Tests

open RzkCore RzkCore.C1 RzkCore.C1.Levels RzkCore.C1.Judgment

private def key (name : String) : Key :=
  ⟨"demo", "r1", "Uniform.mrsk", name, "Decl 0.1", []⟩

private def decl (name : String) (body : Body Level) (names := ["u"])
    (bounds : List LevelConstraint := []) : Decl :=
  ⟨key name, names, bounds, body⟩

private def fails (err : Failure) : Except Failure α → Bool
  | .error e => e == err
  | .ok _ => false

private def u : Level := .var 0
private def v : Level := .var 1
private def ident := decl "id" (.identity (some u) u u .value)
private def pack := decl "pack" (.pack (some u) u (some u) u .value)
private def single (d : Decl) (t : Template) : Plan := ⟨[], d, ⟨[], root d⟩, t⟩

private theorem of_result {earlier d sample p}
    (h : (check earlier d sample).toOption = some p) : check earlier d sample = .ok p := by
  cases e : check earlier d sample <;> simp [e, Except.toOption] at h ⊢
  exact h

private theorem idChecked : check [] ident [0] = .ok (single ident (.identity u)) :=
  of_result (by decide +kernel)

private theorem packChecked : check [] pack [1] = .ok (single pack (.pack u)) :=
  of_result (by decide +kernel)

-- Spell out the dependent C1 judgments independently of the selected recipes.
private abbrev A : Term 0 2 := .var (0 : Fin 2)
private abbrev x : Term 0 2 := .var (Fin.last 1)
private abbrev arrow (n : Nat) : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 1) n n :=
  .mk (.el n (.var (Fin.last 0))) (.el n A)
private abbrev poly (n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 0) (n+1) (max n n) :=
  .mk (.universe n) (.pi (arrow n))

private theorem identityAt (n : Nat) :
    CheckedTyping (.empty .top) (.lam (poly n) (.lam (arrow n) x)) (.pi (poly n)) :=
  check_typing idChecked [n] ⟨rfl, by simp [ident, decl]⟩

private abbrev family (n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 2) (n+1) n :=
  .mk (.universe n) (.el n (.var (Fin.last 2)))
private abbrev makePair (n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 1) n (max (n+1) n) :=
  .mk (.el n (.var (Fin.last 0))) (.sigma (family n))
private abbrev packType (n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 0) (n+1) (max n (max (n+1) n)) :=
  .mk (.universe n) (.pi (makePair n))

private theorem dependentPairAt (n : Nat) :
    CheckedTyping (.empty .top)
      (.lam (packType n) (.lam (makePair n) (.pair (family n) A x))) (.pi (packType n)) :=
  check_typing packChecked [n] ⟨rfl, by simp [pack, decl]⟩

#guard (single ident (.identity u)).height [0] == 2
#guard (single ident (.identity u)).height [1] == 3
#guard (single pack (.pack u)).height [37] == 39

#print axioms identityAt
#print axioms dependentPairAt

-- Equality that happens to hold on the sample cannot justify an annotation.
private def accidental := decl "depends" (.identity (some u) u v .value) ["u", "v"]
private def equalSlots := { accidental with bounds := [.eq u v] }

#guard (Instance.check [] accidental [2, 2] 4 []).toOption.isSome
#guard fails .annotation (Instance.check [] accidental [2, 1] 4 [])
#guard fails .annotation (check [] accidental [2, 2])
#guard (check [] equalSlots [2, 2]).toOption.isSome
#guard fails .bound (check [] equalSlots [2, 1])
#guard fails .scope (check [] {ident with body := .identity (some v) v v .value} [0])
#guard fails .scope (check [] {ident with names := ["u", "u"]} [0, 0])
#guard fails .bare (check [] {ident with body := .identity none u u .value} [0])
#guard fails .binder (check [] {pack with body := .pack (some u) u (some u) u .code} [1])
#guard fails .arity (check [] ident [])
#guard fails .bound (check [] {ident with bounds := [.le (.succ u) u]} [0])

private def alias (name : String) (target : Decl) (args : List Level)
    (bounds : List LevelConstraint := []) : Decl :=
  decl name (.use ⟨0, target.key, args⟩) ["u", "v"] bounds

-- This imported bound holds at the witness but is not entailed by Δ.
private def bounded := decl "bounded" (.identity (some v) v v .value) ["u", "v"] [.le u v]
private def uncheckedBound := alias "use" bounded [u, v]

#guard (Instance.check [bounded] uncheckedBound [1, 2] 4 []).toOption.isSome
#guard fails .bound (Instance.check [bounded] uncheckedBound [2, 1] 4 [])
#guard fails .bound (check [bounded] uncheckedBound [1, 2])
#guard (check [bounded] {uncheckedBound with bounds := [.le u v]} [1, 2]).toOption.isSome

-- The call swaps the parameters, then takes a successor and a maximum.
-- The bound at the leaf is a consequence of those symbolic arguments.
private def imported := decl "transport" (.pack (some v) v (some v) v .value)
  ["u", "v"] [.le u v]
private def middle := alias "middle" imported [.succ v, .max u (.succ v)]
private def outer := alias "outer" middle [v, u]
private def chain : Chain :=
  ⟨[root outer, ⟨middle, [v, u]⟩], ⟨imported, [.succ u, .max v (.succ u)]⟩⟩
private def imports : Plan :=
  ⟨[middle, imported], outer, chain, .pack (.max v (.succ u))⟩

private theorem importsChecked : check [middle, imported] outer [0, 0] = .ok imports :=
  of_result (by decide +kernel)

private theorem importedPairAt (a b : Nat) :
    let n := max b (a+1)
    CheckedTyping (.empty .top)
      (.lam (packType n) (.lam (makePair n) (.pair (family n) A x))) (.pi (packType n)) :=
  check_typing importsChecked [a, b] ⟨rfl, by simp [outer, alias, decl]⟩

#guard (imports.recipe [2, 2]) == .pack 3
#guard (imports.recipe [0, 8]) == .pack 8
#guard (imports.recipe [8, 0]) == .pack 9
#guard fails .stale (check [imported, middle] outer [0, 0])
#guard fails .stale (check [middle, {imported with key := {imported.key with revision := "r2"}}]
  outer [0, 0])
#guard fails .arity (check [imported] (alias "bad" imported [u]) [0, 0])
#guard fails .scope (check [imported] (alias "bad" imported [u, .var 2]) [0, 0])

#print axioms importedPairAt

-- Substitution can identify two slots. The original J is still a maximum,
-- even when choosing J again after substitution would erase that node.
private def collapsed := alias "repeat" equalSlots [u, u]
private def repeated : Plan :=
  ⟨[equalSlots], collapsed, ⟨[root collapsed], ⟨equalSlots, [u, u]⟩⟩, .identity u⟩
private theorem repeatChecked : check [equalSlots] collapsed [1, 3] = .ok repeated :=
  of_result (by decide +kernel)

private theorem sameAfterCollapse (n m : Nat) :
    Specializes [equalSlots] collapsed repeated [n, m] :=
  (check_sound repeatChecked).specialize _ ⟨rfl, by simp [collapsed, alias, decl]⟩

#guard (repeated.chain.leaf.source.body.joins.head?.map Join.selected) == some (.max u v)
#guard (repeated.chain.leaf.body.joins.head?.map Join.selected) == some u
#guard (repeated.recipe [2, 9]) == .identity 2

private def lifted (d : Direction) (e : Option (Direction × Level)) :=
  decl "map" (.liftMap (some u) u u d e)
private def quoted := decl "quote" (.quoteU (some u) (some (.succ u)) (.succ u))
private def decoded := decl "decode" (.viaDecode .zero .zero) []

#guard (check [] (lifted .up (some (.up, u))) [0]).toOption.isSome
#guard (check [] (lifted .down (some (.down, u))) [1]).toOption.isSome
#guard fails .annotation (check [] (lifted .down (some (.up, u))) [1])
#guard fails .annotation (check [] (lifted .up (some (.up, .succ u))) [0])
#guard fails .missingMap (check [] (lifted .up none) [1])
#guard (check [] quoted [2]).toOption.isSome
#guard fails .annotation (check [] {quoted with body := .quoteU (some u) (some u) u} [2])
#guard (check [] decoded []).toOption.isSome
#guard fails .annotation (check [] {decoded with body := .viaDecode (.succ .zero) .zero} [])

-- The judgment star : Unit does not reveal the level of the insertion proof.
private def inserted := decl "convert" (.viaInsert (some u) (.succ u) .reflexive)
private def insertPlan := single inserted (.viaInsert u)
private theorem insertChecked : check [] inserted [0] = .ok insertPlan :=
  of_result (by decide +kernel)

private theorem insertedAt (n : Nat) : Specializes [] inserted insertPlan [n] :=
  (check_sound insertChecked).specialize _ ⟨rfl, by simp [inserted, decl]⟩

example : Accepted [] inserted [4] 7 [] (insertPlan.instantiate [4] 7 []) :=
  (insertedAt 4).instanceAt 7 [] (by decide +kernel) (by intro g h; contradiction)

#guard (insertPlan.recipe [4]).report.targetLevel == 0
#guard (insertPlan.recipe [4]).report.proofLevel == 6
#guard insertPlan.height [4] == 7
#guard (Instance.check [] inserted [4] 7 []).toOption.isSome
#guard fails .height (Instance.check [] inserted [4] 6 [])
#guard fails .replay (check [] {inserted with body := .viaInsert (some u) (.succ u) .falseGuard} [0])
#guard fails .annotation (check [] {inserted with body := .viaInsert (some u) u .reflexive} [0])

-- Preserve the exact open block and the unused level argument in the grant.
private def assumption := decl "given" (.assumeCode (some u)) ["u", "v"]
private def client := alias "useGiven" assumption [v, u]
private def openPlan : Plan :=
  ⟨[assumption], client, ⟨[root client], ⟨assumption, [v, u]⟩⟩, .assumeCode v⟩
private theorem openChecked : check [assumption] client [0, 0] = .ok openPlan :=
  of_result (by decide +kernel)

private theorem openAt (a b : Nat) :
    CheckedTyping ((Block.empty .top : Block 0 0).snoc (.universe b)) (.var (Fin.last 0)) (.universe b) :=
  check_typing openChecked [a, b] ⟨rfl, by simp [client, alias, decl]⟩

example (a b : Nat) (grants : List Requirement) (h : Nat)
    (ok : Accepted [assumption] client [a, b] h grants (openPlan.instantiate [a, b] h grants)) :
    ⟨assumption, [b, a]⟩ ∈ grants := ok.grant (by change 1 ≠ 0; decide)

#guard (check [] (decl "unit" .assumeUnit []) []).toOption.isSome
#guard (check [] (decl "star" .star []) []).toOption.isSome
#guard openPlan.height [4, 0] == 5
#guard (Instance.check [assumption] client [4, 0] 5 [⟨assumption, [0, 4]⟩]).toOption.isSome
#guard fails .authorization (Instance.check [assumption] client [4, 0] 5 [])
#guard fails .authorization (Instance.check [assumption] client [4, 0] 5 [⟨assumption, [0, 3]⟩])

-- The sample bounds no other valuation. The same accepted identity has
-- no common finite height, even just for the target levels in its forest.
private theorem noCommonHeight :
    ¬ ∃ h, ∀ n, Fits ((single ident (.identity u)).recipe [n]).report h := by
  rintro ⟨h, fits⟩
  have inTarget : h + 1 ∈ (Recipe.identity h).report.targetLevels := List.Mem.head _
  exact Nat.not_lt_of_le (Nat.le_succ h) ((fits h).1 _ inTarget)

-- Moving the proof-only level changes the required model headroom while
-- leaving both the term and type of the conclusion untouched.
private theorem insertionLowerBound (n h : Nat)
    (fit : Fits (insertPlan.recipe [n]).report h) : n + 3 ≤ h := by
  have inProof : n + 2 ∈ (Recipe.viaInsert n .reflexive).report.proofLevels :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  exact fit.2 _ inProof

#print axioms noCommonHeight
#print axioms insertionLowerBound
#print axioms sameAfterCollapse
#print axioms insertedAt
#print axioms openAt
#print axioms below_sound
#print axioms discharges_sound
#print axioms Template.replay
#print axioms Plan.levels
#print axioms Plan.footprint
#print axioms check_sound
#print axioms check_typing

end RzkSource.C1.Instance.Schema.Tests
