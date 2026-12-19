import RzkSource.C1.UniverseInstance

/-! #2180. Supplied valuations of the resolved Decl 0.1 templates.
The examples with check_typing reduce the executable checker in the Lean
kernel. The remaining guards also exercise rejection stages and trace data.
-/

namespace RzkSource.C1.Instance.Tests

open RzkCore RzkCore.C1 RzkCore.C1.Levels RzkCore.C1.Judgment

private def key (name : String) (rev := "r1") : Key :=
  ⟨"demo", rev, "Declarations.mrsk", name, "Decl 0.1", []⟩

private def decl (name : String) (body : Body Level) (names := ["u"])
    (bounds : List LevelConstraint := []) : Decl :=
  ⟨key name, names, bounds, body⟩

private def called (name : String) (callee : Decl) (args : List Level)
    (names := ["u"]) (earlier := 0) : Decl :=
  decl name (.use ⟨earlier, callee.key, args⟩) names

private def fails (stage : Failure) : Except Failure α → Bool
  | .ok _ => false
  | .error e => e == stage

private def yields (expected : Recipe) (r : Except Failure Result) : Bool :=
  r.toOption.map Result.recipe == some expected

private def u : Level := .var 0
private def v : Level := .var 1
private def identity (l : Level) : Body Level := .identity (some l) l l .value
private def ident := decl "id" (identity u)
private def pack := decl "pack" (.pack (some u) u (some u) u .value)

private abbrev Typed (r : Recipe) :=
  CheckedTyping r.subject.context r.subject.term r.subject.type

private theorem idZero : Typed (.identity 0) :=
  check_typing (earlier := []) (d := ident) (values := [0]) (height := 2) (grants := [])
    (by decide +kernel)

private theorem idOne : Typed (.identity 1) :=
  check_typing (earlier := []) (d := ident) (values := [1]) (height := 3) (grants := [])
    (by decide +kernel)

private theorem packOne : Typed (.pack 1) :=
  check_typing (earlier := []) (d := pack) (values := [1]) (height := 3) (grants := [])
    (by decide +kernel)

-- Spell out the expected dependent terms independently of the recipe.
private abbrev A : Term 0 2 := .var (0 : Fin 2)
private abbrev x : Term 0 2 := .var (Fin.last 1)

private abbrev arrow (n : Nat) : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 1) n n :=
  .mk (.el n (.var (Fin.last 0))) (.el n A)

private abbrev poly (n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 0) (n+1) (max n n) :=
  .mk (.universe n) (.pi (arrow n))

example : CheckedTyping (.empty .top) (.lam (poly 0) (.lam (arrow 0) x)) (.pi (poly 0)) := idZero
example : CheckedTyping (.empty .top) (.lam (poly 1) (.lam (arrow 1) x)) (.pi (poly 1)) := idOne

private abbrev family : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 2) 2 1 :=
  .mk (.universe 1) (.el 1 (.var (Fin.last 2)))
private abbrev makePair : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 1) 1 2 :=
  .mk (.el 1 (.var (Fin.last 0))) (.sigma family)
private abbrev packType : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 0) 2 2 :=
  .mk (.universe 1) (.pi makePair)

example : CheckedTyping (.empty .top)
    (.lam packType (.lam makePair (.pair family A x))) (.pi packType) := packOne

#guard yields (.identity 0) (check [] ident [0] 2 [])
#guard yields (.identity 1) (check [] ident [1] 3 [])
#guard fails .height (check [] ident [1] 2 [])
#guard yields (.pack 0) (check [] pack [0] 2 [])
#guard fails .binder (check [] {pack with body := .pack (some u) u (some u) u .code} [0] 2 [])
#guard fails .bare (check [] {ident with body := .identity none u u .value} [0] 2 [])
#guard fails .annotation (check [] {ident with body := .identity (some u) u (.succ u) .value} [0] 3 [])
#guard fails .stale (check [] {ident with key := key "id" ""} [0] 2 [])
#guard fails .arity (check [] ident [] 3 [])
#guard fails .arity (check [] ident [0, 1] 3 [])
#guard fails .scope (check [] {ident with names := ["u", "u"]} [0, 1] 3 [])
#guard fails .scope (check [] {ident with bounds := [.eq v .zero]} [0] 3 [])
#guard fails .scope (check [] {ident with body := identity v} [0] 3 [])

-- Arithmetic mentions do not themselves demand another C1 classifier.
private def constrained := decl "constrained" (identity u) ["u", "v"]
  [.le (.succ u) v, .eq (.max u v) v]
#guard yields (.identity 0) (check [] constrained [0, 9] 2 [])
#guard fails .bound (check [] constrained [2, 1] 5 [])
#guard fails .bound (check [] {ident with bounds := [.eq u (.succ .zero)]} [0] 3 [])
#guard yields (.identity 1) (check [] {ident with bounds := [.eq u (.succ .zero)]} [1] 3 [])

private def cycle := decl "cycle" (identity u) ["u", "v"] [.le (.succ u) v, .le v u]
#guard fails .bound (check [] cycle [0, 1] 3 [])
#guard fails .bound (check [] cycle [1, 0] 3 [])

-- This particular cycle is impossible at *every* valuation by arithmetic.
example (vs : List Nat) (h : Nat) (out : Result) : check [] cycle vs h [] ≠ .ok out := by
  intro ok
  have good := check_sound ok
  have a := good.constraints (.le (.succ u) v) (by simp [cycle, decl])
  have b := good.constraints (.le v u) (by simp [cycle, decl])
  simp only [LevelConstraint.holds, Level.eval] at a b
  omega

-- An evaluated level coincidence cannot replace the recorded Max or J.
private def mixed := decl "mixed" (.identity (some u) u v .value) ["u", "v"]
#guard yields (.identity 1) (check [] mixed [1, 1] 3 [])
#guard fails .annotation (check [] mixed [1, 0] 3 [])
#guard (check [] mixed [1, 1] 3 []).toOption.bind
  (fun r => r.chain.leaf.source.body.joins.head?.map Join.selected) == some (.max u v)
#guard (Join.selected ⟨.succ u, u⟩) == .succ u

-- Substitution itself may identify the two slots. Still keep the original
-- maximum, and apply substitution to it, instead of choosing J again.
private def collapse := called "collapse" mixed [u, u]
private def collapsed := (check [mixed] collapse [0] 2 []).toOption
#guard (collapsed.bind (fun r => r.chain.leaf.source.body.joins.head?.map Join.selected)) ==
  some (.max u v)
#guard (collapsed.bind (fun r => r.chain.leaf.body.joins.head?.map Join.selected)) == some u

-- Complete universe annotations and maps.
private def univDecl := decl "q" (.quoteU (some u) (some (.succ u)) (.succ u))
#guard yields (.quoteU 0) (check [] univDecl [0] 3 [])
#guard fails .annotation (check [] {univDecl with body := .quoteU (some u) (some u) u} [0] 3 [])
#guard fails .annotation (check [] {univDecl with body := .quoteU (some u) (some (.succ u)) u} [1] 5 [])
#guard fails .bare (check [] {univDecl with body := .quoteU none (some u) u} [1] 5 [])

private def liftMap (dir : Direction) (step : Option (Direction × Level)) :=
  decl "map" (.liftMap (some u) u u dir step)
#guard yields (.liftMap 0 .up) (check [] (liftMap .up (some (.up, u))) [0] 2 [])
#guard yields (.liftMap 1 .down) (check [] (liftMap .down (some (.down, u))) [1] 3 [])
#guard fails .missingMap (check [] (liftMap .up none) [0] 3 [])
#guard fails .missingMap (check [] (liftMap .down none) [1] 4 [])
#guard fails .annotation (check [] (liftMap .up (some (.down, u))) [1] 4 [])
#guard fails .annotation (check [] (liftMap .up (some (.up, .succ u))) [1] 4 [])


-- Two imports, a simultaneous permutation, successor and maximum.
-- Every argument is interpreted in the caller, never recursively in its image.
private def flipped := called "flip" constrained [v, u] ["s", "t"]
private def client := called "client" flipped [.max u (.succ v), v] ["t", "s"]
private def env := [flipped, constrained]

#guard yields (.identity 1) (check env client [2, 1] 3 [])
#guard fails .bound (check [constrained] flipped [0, 1] 3 [])
#guard fails .stale (check [flipped] client [2, 1] 3 [])
#guard fails .stale (check [constrained, flipped] client [2, 1] 3 [])
#guard fails .stale (check [flipped, {constrained with key := key "constrained" "r2"}]
  client [2, 1] 3 [])
#guard fails .stale (check [client] client [2, 1] 3 [])
#guard fails .arity (check [constrained] (called "short" constrained [u]) [0] 2 [])
#guard fails .arity (check [ident] (called "extra" ident [u, u]) [0] 2 [])
#guard fails .scope (check [ident] (called "bad" ident [v]) [0] 2 [])
#guard fails .scope (check [{ident with body := identity v}] (called "bad" ident [u]) [0] 2 [])

private def imported := (check env client [2, 1] 3 []).toOption
#guard (imported.map (fun r => r.chain.leaf.args)) == some [v, .max u (.succ v)]
#guard (imported.map (fun r => r.chain.leaf.values (valuation [2, 1]))) == some [1, 2]
#guard (imported.map (fun r => r.chain.leaf.body)) == some (identity v)
#guard (imported.map (fun r => r.chain.leaf.bounds)) ==
  some [.le (.succ v) (.max u (.succ v)), .eq (.max v (.max u (.succ v))) (.max u (.succ v))]
#guard (imported.map (fun r => r.chain.callers.map (·.source.key.name))) ==
  some ["client", "flip"]

private theorem importedId : Typed (.identity 1) :=
  check_typing (earlier := env) (d := client) (values := [2, 1]) (height := 3) (grants := [])
    (by decide +kernel)

-- Exact agreement on the selected key alone cannot license a cross-profile import.
private def alternate (d : Decl) : Decl := {d with key := {d.key with profile := "Other"}}
private def foreignId := alternate ident
private def refId := called "refId" foreignId [u]
#guard fails .stale (check [foreignId] refId [0] 2 [])
#guard yields (.identity 0) (check [foreignId] (alternate refId) [0] 2 [])
-- The first edge agrees. Only the second edge switches profiles.
#guard fails .stale (check [refId, foreignId] (called "top" refId [u]) [0] 2 [])
example : (check [foreignId] refId [0] 2 []).toOption = none := by decide +kernel

-- Older declarations need not be adjacent. A wrong occurrence is stale.
#guard yields (.identity 0) (check [pack, ident] (called "z" ident [u] ["u"] 1) [0] 2 [])
#guard fails .stale (check [pack, ident] (called "z" ident [u]) [0] 2 [])

-- Same subject, three heights. Proof annotations alone can raise the bound.
private def direct := decl "proof" .star []
private def decoded := decl "proof" (.viaDecode .zero .zero) []
private def inserted (reason : Reason) := decl "proof" (.viaInsert (some u) (.succ u) reason)

#guard yields .star (check [] direct [] 1 [])
#guard fails .height (check [] direct [] 0 [])
#guard yields .viaDecode (check [] decoded [] 2 [])
#guard fails .height (check [] decoded [] 1 [])
#guard fails .annotation (check [] (decl "bad" (.viaDecode .zero u)) [1] 3 [])
#guard yields (.viaInsert 0 .reflexive) (check [] (inserted .reflexive) [0] 3 [])
#guard fails .height (check [] (inserted .reflexive) [0] 2 [])
#guard fails .replay (check [] (inserted .falseGuard) [0] 3 [])
#guard fails .scope (check [] (decl "bad" (.viaInsert (some u) (.succ v) .reflexive)) [0] 3 [])
#guard fails .annotation (check [] (decl "bad" (.viaInsert (some u) u .reflexive)) [0] 3 [])
#guard (Recipe.viaInsert 0 .reflexive).report.targetLevel == 0
#guard (Recipe.viaInsert 0 .reflexive).report.proofLevel == 2
#guard (Recipe.viaInsert 0 .reflexive).report.reserve == 2
#guard requiredHeight (Recipe.viaInsert 0 .reflexive).report == 3

private def useProof := called "proofClient" (inserted .reflexive) [.succ u]
#guard yields (.viaInsert 1 .reflexive) (check [inserted .reflexive] useProof [0] 4 [])
#guard fails .height (check [inserted .reflexive] useProof [0] 3 [])
#guard fails .replay (check [inserted .falseGuard] useProof [0] 4 [])

-- A valid alternative proof of Unit cannot authorize the written failed replay.
example : (check [] (inserted .falseGuard) [0] 3 []).toOption = none := by decide +kernel

-- A.h is an authorized variable. Two alias edges preserve its context,
-- its source, its exact valuation (including v) and the sole requirement.
private def hyp := decl "A.h" (.assumeCode (some u)) ["u", "v"]
private def caller := called "B.q" hyp [v, u] ["a", "b"]
private def user := called "C.r" caller [u, .zero]
private def grants : List Requirement := [⟨hyp, [0, 4]⟩]
private def withGrant := check [caller, hyp] user [4] 2 grants

#guard yields (.assumeCode 0) withGrant
#guard (withGrant.toOption.map Result.requirements) == some grants
#guard fails .authorization (check [caller, hyp] user [4] 2 [])
#guard fails .authorization (check [caller, hyp] user [5] 2 grants)
#guard fails .authorization (check [caller, hyp] user [4] 2 [⟨hyp, [4, 0]⟩])
#guard fails .authorization (check [caller, hyp] user [4] 2 [⟨{hyp with body := .assumeUnit}, [0, 4]⟩])
#guard fails .authorization (check [caller, hyp] user [4] 2 [⟨{hyp with key := key "A.h" "old"}, [0, 4]⟩])
#guard fails .arity (check [] hyp [0] 2 [⟨hyp, [0]⟩])

private theorem importedHyp : Typed (.assumeCode 0) :=
  check_typing (earlier := [caller, hyp]) (d := user) (values := [4]) (height := 2)
    (grants := grants) (by decide +kernel)

example : CheckedTyping ((Block.empty (k := 0) .top).snoc (.universe 0))
    (.var (Fin.last 0)) (.universe 0) := importedHyp

private def assumption := decl "A.p" .assumeUnit []
private def aliasB := called "B" assumption [] []
private def aliasC := called "C" aliasB [] []
private def budget : List Requirement := [⟨assumption, []⟩]
private def permitted := check [aliasB, assumption] aliasC [] 1 budget

#guard yields .assumeUnit permitted
#guard fails .authorization (check [aliasB, assumption] aliasC [] 1 [])
#guard permitted.toOption.any (fun old =>
  (recheck [aliasB, assumption] aliasC [] 1 budget old).toOption.isSome)

-- Change only the transitive declaration while retaining its key and type.
-- A fresh run no longer needs the grant. The cached result must be refused.
private def changed := {assumption with body := Body.star}
#guard yields .star (check [aliasB, changed] aliasC [] 1 [])
#guard permitted.toOption.any (fun old =>
  fails .stale (recheck [aliasB, changed] aliasC [] 1 budget old))
#guard imported.any (fun old => fails .stale (recheck env client [3, 1] 3 [] old))
#guard imported.any (fun old => fails .stale (recheck env client [2, 1] 4 [] old))

#print axioms Level.eval_replace
#print axioms Level.WellScoped.replace
#print axioms Level.WellScoped.eval_congr
#print axioms LevelConstraint.holds_replace
#print axioms fits_of_height
#print axioms Body.eval_replace
#print axioms Body.replace_comp
#print axioms Frame.eval_call
#print axioms Join.selected_eval
#print axioms check_sound
#print axioms check_typing
#print axioms Accepted.constraints
#print axioms Accepted.instances
#print axioms Accepted.specialization
#print axioms Accepted.footprint
#print axioms Accepted.join
#print axioms Accepted.formation
#print axioms Accepted.grant
#print axioms recheck_iff
#print axioms recheck_sound
#print axioms idZero
#print axioms idOne
#print axioms packOne
#print axioms importedId
#print axioms importedHyp

end RzkSource.C1.Instance.Tests
