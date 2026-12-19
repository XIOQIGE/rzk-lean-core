import RzkSource.C1.SectionElaboration
import RzkSource.C1.SelectorSource

/-!
# Canonical UTF-8 declarations, independent role checks and mutation tests

The inputs below are actual bytes, authored separately from the printer.
The ambient slots are A, a, b and the supplied projection p. The ordinary
section introduces x and y. The prefix survives the section exit.
-/

namespace RzkSource.C1.Section.Tests

open RzkCore.C1 RzkCore.C1.Judgment
open Instance (Key Decl)

private def key (name : String) (options := ["transparent"]) (rev := "r1") : Key :=
  ⟨"demo", rev, "Lib.mrsk", name, "Decl 0.1", options⟩

private def params : Prefix := ⟨0, "A", "a", "b", "p", .first, none⟩

private def base : Context :=
  ⟨[], {key "S.pick" with path := "User.mrsk"}, "pick", params, 5, [], .directed, []⟩

private def sectionText (signature body : String) (imports := "") : String :=
  imports ++ "#section S\n#variable (x : A)\n#variable (y : A)\n#define pick : " ++
    signature ++ " := " ++ body ++ "\n#end S\n"

private def program (body : String) (e := base) (expected := "A") : Input :=
  ⟨e, (sectionText expected body).toUTF8⟩

private def app (body : String) (e : Context) (expected := "A") : Input :=
  ⟨e, (sectionText expected body "#import Lib\n").toUTF8⟩

private def implicitSlot := ["transparent", "implicit:A"]
private def u : RzkCore.Level := .var 0
private def ident : Decl :=
  ⟨key "Lib.id" implicitSlot, ["u"], [], .identity (some u) u u .value⟩
private def relay : Decl :=
  ⟨key "Lib.relay" implicitSlot, ["u"], [], .use ⟨0, ident.key, [u]⟩⟩
private def lib (name : String) (d : Decl) : Entry := ⟨d, name, some "Lib", none, true⟩
private def library : Context := { base with earlier := [lib "relay" relay, lib "id" ident] }

private def run (i : Input) := check 4096 i

private def fails (stage : Stage) : Except Failure α → Bool
  | .error e => e.stage == stage
  | .ok _ => false

private def yields (a : Action) (i : Input) : Bool :=
  (run i).toOption.map Evidence.action == some a

private def good := program "x"
private def other := program "y"
private def callX := app "Lib.relay.{0} x" library
private def line : Input :=
  ⟨base, "#section S\n#variable [i : II]\n#define pick : D := w i\n#end S\n".toUTF8⟩

-- Closed-over-section targets spelled independently of the elaborator.
private abbrev yLabel : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 4) 0 0 :=
  .mk (decoded 0 3) (decoded 0 4)
private abbrev xLabel : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 3) 0 0 :=
  .mk (decoded 0 2) (.pi yLabel)

private theorem fromBytes :
    CheckedTyping (ambient 0) (.lam xLabel (.lam yLabel (.var (3 : Fin 5)))) (.pi xLabel) :=
  check_action (i := good) (fuel := 4096) (a := .keep .x) (by decide +kernel)

-- Keep the expensive footprint fold out of kernel normalization for
-- this larger example. Check the bytes, import and target independently
-- here, then run the full check and recheck below.
example : (read 4096 callX.bytes).toOption = some
    ⟨"S", .objects "x" "A" "y" "A", "pick", .named "A",
      .call ⟨"Lib", "relay", 0, .omitted, "x"⟩⟩ := by decide +kernel

example : (Instance.check [ident] relay [0] 5 []).toOption.map Instance.Result.recipe =
    some (.identity 0) := by decide +kernel

private theorem throughTwoCalls :
    CheckedTyping (ambient 0)
      (.lam xLabel (.lam yLabel (applyIdentity 0 (.var (0 : Fin 5)) (.var (3 : Fin 5)))))
      (.pi xLabel) :=
  Verify.verifyTyping_sound (proof := (Action.applyId .x).forest 0 .first) (by
    simp only [Verify.verifyTyping, Option.isSome_map]
    decide +kernel)

private theorem withShape :
    CheckedTyping (ambient 0) (.abs segment (.line (.coord (0 : Fin 1)))) (.extension segment) :=
  check_action (i := line) (fuel := 4096) (a := .line) (by decide +kernel)

-- #2175 at its exact closed selector type supplies a separate control
-- on the same-typed swap, without changing the original source profile.
#guard (Selector.Source.check
  "#define pick (A : U 0) (x : A) (y : A) : A := x".toUTF8).toOption.isSome
#guard yields (.keep .x) good
#guard yields (.keep .y) other
#guard yields (.keep .parameter) (program "p")
#guard yields (.keep .first) (program "a")
#guard yields (.keep .second) (program "b")
#guard yields (.keep .x) (program "x" base "El[0] A")
#guard yields .line line

#print axioms fromBytes
#print axioms throughTwoCalls
#print axioms withShape

private def inspect (i : Input) (f : Evidence → Bool) : Bool := (run i).toOption.any f

private def stale (i j : Input) : Bool :=
  inspect i fun out => fails .stale (recheck 4096 j out)

private def missing (i : Input) (d : Dependency) : Bool :=
  inspect i fun out =>
    out.dependencies.contains d &&
      fails .dependency (recheck 4096 i {out with dependencies := out.dependencies.erase d})

private def renamed : Input :=
  ⟨base, "#section S\n#variable (z : A)\n#variable (t : A)\n#define pick : A := z\n#end S\n".toUTF8⟩
private def singleEdit (old new : String) (i : Input := good) : Input :=
  {i with bytes := ((String.fromUTF8? i.bytes).getD "" |>.replace old new).toUTF8}

#guard yields (.keep .x) renamed
#guard stale good renamed
#guard stale good other
#guard inspect good fun e => fails .invalid (recheck 4096 good {e with action := .keep .y})
#guard inspect good fun e => (recheck 4096 good e).toOption.isSome
#guard inspect good fun e => e.exposed == ["pick"] && !(e.exposed.contains "x")
#guard inspect callX fun e => e.exposed == ["pick"] && !(e.exposed.contains "Lib.id")
#guard fails .scope (run (singleEdit "(y" "(x"))
#guard fails .scope (run (singleEdit "(x" "(p"))
#guard fails .scope (run (singleEdit "#end S" "#end T"))
#guard fails .scope (run (singleEdit " S\n" " T\n"))
#guard yields (.keep .x) {singleEdit " S\n" " T\n" with context := {base with current := key "T.pick"}}
#guard fails .scope (run (program "x" {base with current := key "S.pick" ["opaque"]}))
#guard fails .scope (run (program "x" {base with earlier :=
  [⟨{ident with key := base.current}, "pick", some "S", none, true⟩]}))
#guard fails .scope (run (program "x" {base with earlier :=
  [⟨{ident with key := key "pick"}, "pick", none, none, true⟩]}))
#guard fails .scope (run (program "i"))
#guard fails .scope (run (singleEdit "w i" "i" line))
#guard fails .scope (run (program "w x" base "D"))
#guard fails .wrongLock (run (program "x" {base with locks := ["R"]}))
#guard fails .unsupported (run {line with context := {base with mode := .flat}})
#guard fails .unsupported (run (program "λ z ⇒ z"))
#guard fails .encoding (run {good with bytes := ⟨#[255]⟩})
#guard fails .timeout (check (good.bytes.size-1) good)
#guard (check good.bytes.size good).toOption.isSome
#guard fails .expected (run (singleEdit "(y : A)" "(y : b)"))
#guard fails .expected (run (program "x" base "Unit"))
#guard fails .expected (run (program "x" base "El[1] A"))
#guard fails .height (run (program "x" {base with height := 1}))

-- Eventual C1 terms can coincide without the original references coinciding.
example : Ref.term .first .parameter = Ref.term .first .first := rfl
example : Ref.term .second .parameter = Ref.term .second .second := rfl
#guard stale (program "p") (program "a")
#guard stale (program "p") (program "p" {base with params := {params with projection := .second}})
#guard missing (program "p") (.localRef .parameter)
#guard missing (program "p") (.external .first)
#guard missing good (.localRef .x)

private def constant := program "⋆" base "Unit"
#guard yields .star constant
#guard missing constant (.typeUse .typeX 0)
#guard missing constant (.typeUse .typeY 0)
#guard inspect constant fun e =>
  e.source.span .argument == ⟨70, 73⟩ &&
    constant.bytes.extract (e.source.span .argument).start (e.source.span .argument).stop == "⋆".toUTF8
#guard missing line .shapeBinder
#guard missing line .shapeUse

private def codeGrant : Decl := ⟨key "A" ["assume"], ["u"], [], .assumeCode (some u)⟩
private def authorized : Context :=
  {base with params := {params with origin := some codeGrant}, grants := [⟨codeGrant, [0]⟩]}

#guard yields (.keep .parameter) (program "p" authorized)
#guard missing (program "⋆" authorized "Unit") (.hypothesis ⟨codeGrant, [0]⟩)
#guard fails .authorization (run (program "p" {authorized with grants := []}))
#guard fails .authorization (run (program "p" {authorized with grants := [⟨codeGrant, [1]⟩]}))
#guard fails .dependency (run (program "p" {authorized with
  params := {params with origin := some {codeGrant with key := key "A" ["transparent"]}}}))
#guard fails .scope (run (program "unknown"))
#guard stale good (program "x" authorized)

-- Both spellings of the optional type argument and a positional control.
private def ordinary : Context :=
  {base with earlier := [lib "id" {ident with key := key "Lib.id"}]}
private def explicitX := app "Lib.relay.{0} {A := A} x" library
private def unitId := app "Lib.id.{0} {A := quote[0] Unit} ⋆" library "Unit"

#guard yields (.applyId .x) callX
#guard yields (.applyId .x) explicitX
#guard yields (.applyId .x) (app "Lib.id.{0} A x" ordinary)
#guard yields .applyUnit unitId
#guard yields .applyUnit (app "Lib.id.{0} (quote[0] Unit) ⋆" ordinary "Unit")
#guard stale callX explicitX
#guard missing callX (.codeArgument 0 .omitted (.named "A"))
#guard missing callX (.direct relay.key [0])
#guard missing callX (.transitive ident.key [0])
#guard missing unitId .convertArgument
#guard missing unitId .convertResult
#guard fails .argument (run (app "Lib.id.{0} {A := A} x" ordinary))
#guard fails .argument (run (app "Lib.id.{0} x" ordinary))
#guard fails .argument (run (app "Lib.id.{0} A x" library))
#guard fails .argument (run (app "Lib.id.{0} {A := b} x" library))
#guard fails .ambiguous (run (app "Lib.id.{0} ⋆" library "Unit"))
#guard fails .level (run (app "Lib.id.{1} x" library))
#guard fails .expected (run (app "Lib.id.{0} x" library "Unit"))
#guard fails .dependency (run (app "Lib.id.{0} x" base))
#guard fails .dependency (run (singleEdit "#import Lib" "#import Oth" callX))
#guard fails .dependency (run (app "Lib.relay.{0} x" {library with
  earlier := [lib "id" ident, lib "relay" relay]}))
#guard fails .dependency (run (app "Lib.relay.{0} x" {library with earlier :=
  [lib "relay" relay, lib "id" {ident with key := key "Lib.id" implicitSlot "r2"}]}))
#guard fails .dependency (run (app "Lib.id.{0} x" {base with
  earlier := [lib "id" {ident with body := .pack (some u) u (some u) u .value}]}))
#guard fails .level (run (app "Lib.id.{0} x" {base with
  earlier := [lib "id" {ident with bounds := [.le (.succ u) u]}]}))
#guard fails .dependency (run (app "Lib.relay.{0} x" {library with
  earlier := [lib "relay" {relay with body := .use ⟨0, ident.key, [.succ u]⟩}, lib "id" ident]}))

private def large : Context := {library with params := {params with level := 2}}
#guard yields (.applyId .y) (app "Lib.relay.{2} y" large)
#guard fails .level (run (app "Lib.relay.{0} y" large))
#guard fails .height (run (app "Lib.id.{2} x" {large with height := 3}))
#guard yields (.raise .parameter) (program "up[2] p" large "Lift[2] A")
#guard fails .coercion (run (program "p" large "Lift[2] A"))
#guard fails .coercion (run (program "up[0] p" large "Lift[2] A"))
#guard fails .expected (run (program "up[2] p" large "Lift[1] A"))
#guard fails .unsupported (run (program "down[2] p" large))

#print axioms Projection.checked
#print axioms check_sound
#print axioms check_action
#print axioms recheck_iff
#print axioms recheck_sound
#print axioms recheck_input
#print axioms same_input
#print axioms Elaborates.located
#print axioms Elaborates.fresh
#print axioms Elaborates.local_fresh
#print axioms Elaborates.annotations
#print axioms Elaborates.parameter
#print axioms Elaborates.reference
#print axioms Elaborates.grants
#print axioms Elaborates.conversions
#print axioms Elaborates.callee
#print axioms Elaborates.no_swap
#print axioms Elaborates.omission

-- The fully annotated spelling remains available for both section
-- binders, the result, the universe argument and the omitted code slot.
private def annotated : Input :=
  ⟨library, ("#import Lib\n#section S\n#variable (x : El[0] A)\n#variable (y : El[0] A)\n" ++
    "#define pick : El[0] A := Lib.relay.{0} {A := A} x\n#end S\n").toUTF8⟩

#guard yields (.applyId .x) annotated
#guard stale annotated callX
#guard fails .expected (run (singleEdit "(x : El[0] A)" "(x : El[1] A)" annotated))
#guard fails .syntax (run (app "Lib.id.{00} x" library))
#guard match run (app "Lib.id x" library) with
  | .error e => e.stage == .missingLevel && e.span == ⟨85, 85⟩
  | _ => false
#guard fails .unsupported (run (singleEdit "#end S\n" "#end S\ntrailing\n"))
#guard inspect good fun e => (e.source.span .argument).start == 67
#guard inspect callX fun e =>
  let span := e.source.span .supplied
  span.start == span.stop && span.stop == (e.source.span .argument).start
#guard match run (program "up[1] x" base "Lift[0] A") with
  | .error e => e.stage == .coercion &&
    (program "up[1] x" base "Lift[0] A").bytes.extract e.span.start e.span.stop == "up[1]".toUTF8
  | _ => false
#guard match run (singleEdit "#end S" "#end T") with
  | .error e => e.stage == .scope &&
    (singleEdit "#end S" "#end T").bytes.extract e.span.start e.span.stop == "#end T".toUTF8
  | _ => false

-- Change only the environment or the proposal. A replacement with the
-- same type, recipe and spelling still has to come from the current input.
private def replacement : Context :=
  {library with earlier :=
    [lib "relay" {relay with key := key "Lib.relay" implicitSlot "r2"}, lib "id" ident]}
private def changed := app "Lib.relay.{0} x" replacement

#guard yields (.applyId .x) changed
#guard inspect callX fun e => (recheck 4096 callX e).toOption.isSome
#guard stale callX changed
#guard inspect callX fun e =>
  fails .invalid (recheck 4096 callX {e with action := .applyId .y})
#guard inspect callX fun e =>
  fails .invalid (recheck 4096 callX {e with link := none})
#guard fails .scope (run (program "x" {library with
  earlier := [lib "id" ident, lib "id" ident]}))
#guard fails .scope (run (singleEdit "w i" "w a" line))
#guard fails .scope (run (singleEdit "(x" "(pick"))
#guard missing (program "up[0] p" base "Lift[0] A") (.up 0)
#guard missing (program "a") (.prefixArgument .first)
#guard fails .dependency (run (app "Lib.relay.{0} x" {library with earlier :=
  [ lib "relay" {relay with body := .use ⟨0, key "Lib.id" ["opaque"], [u]⟩},
    lib "id" {ident with key := key "Lib.id" ["opaque"]} ]}))

-- A section occurrence and a namespace occurrence can have exactly
-- the same origin key. Only the section drops Other from its public name.
private def earlier (name : String) (isSection : Bool) : Entry :=
  let k := {key ("Other." ++ name) implicitSlot with path := "User.mrsk"}
  ⟨{ident with key := k}, name, if isSection then none else some "Other",
    if isSection then some "Other" else none, true⟩

private def inScope (name : String) (isSection : Bool) : Input :=
  program "x" {base with earlier := [earlier name isSection]}

#guard (earlier "pick" true).source == (earlier "pick" false).source
#guard yields (.keep .x) (inScope "pick" false)
#guard fails .scope (run (inScope "pick" true))
#guard yields (.keep .x) (inScope "x" false)
#guard fails .scope (run (inScope "x" true))
#guard yields (.keep .x) (inScope "p" false)
#guard fails .scope (run (inScope "p" true))
#guard stale (inScope "old" true) (inScope "old" false)
#guard fails .scope (run (program "x" {base with earlier :=
  [{earlier "pick" true with name := "free"}]}))

-- A section inside Lib is still referenced as Lib.id. Its origin key
-- remains Lib.Inner.id in the instance check and dependency list.
private def scopedId : Entry :=
  ⟨{ident with key := key "Lib.Inner.id" implicitSlot}, "id", some "Lib", some "Inner", true⟩
private def fromInner := app "Lib.id.{0} x" {base with earlier := [scopedId]}

#guard yields (.applyId .x) fromInner
#guard missing fromInner (.direct scopedId.source.key [0])
#guard fails .scope (run (app "Lib.id.{0} x" {base with earlier := [scopedId, lib "id" ident]}))
#guard fails .dependency (run (app "Lib.id.{0} x" {base with
  earlier := [{scopedId with visible := false}]}))
private def hidden : Context :=
  {library with earlier := [lib "relay" relay, {lib "id" ident with visible := false}]}
#guard yields (.applyId .x) (app "Lib.relay.{0} x" hidden)
#guard fails .dependency (run (app "Lib.id.{0} x" hidden))
#guard fails .dependency (run (app "Lib.id.{0} x" {library with current := key "S.pick"}))
#guard fails .dependency (run (app "Lib.relay.{0} x" {library with current := key "S.pick"}))

-- Local entries cannot opt out of the public collision check by
-- claiming to be hidden. Only transitive imports can occupy hidden slots.
private def forged (name : String) : Input :=
  program "x" {base with earlier := [{earlier name true with visible := false}]}

#guard fails .scope (run (forged "pick"))
#guard fails .scope (run (forged "x"))
#guard fails .scope (run (forged "p"))
#guard fails .scope (run (forged "unrelated"))

-- The origin strings below are identical, but the two files and the
-- public names differ. The written use still selects the imported id.
private def disjoint : Input :=
  ⟨{library with current := {base.current with name := "Lib.id"}, publicName := "id"},
    ("#import Lib\n#section Lib\n#variable (x : A)\n#variable (y : A)\n" ++
      "#define id : A := Lib.id.{0} p\n#end Lib\n").toUTF8⟩

#guard yields (.applyId .parameter) disjoint
#guard missing disjoint (.direct ident.key [0])
#guard fails .scope (run {disjoint with context :=
  {disjoint.context with current := {disjoint.context.current with path := ident.key.path}}})

-- Even a hidden leaf and an authorized prefix must agree on the source
-- of a declaration when the repository, revision, file and origin match.
private def hiddenA (path : String) : Entry :=
  ⟨{ident with key := {key "A" implicitSlot with path := path}}, "A", none, none, false⟩

private def viaHiddenA (path : String) : Input :=
  let dep := hiddenA path
  let alias : Decl := {relay with body := .use ⟨0, dep.source.key, [u]⟩}
  app "Lib.relay.{0} p" {authorized with earlier := [lib "relay" alias, dep]}

#guard fails .dependency (run (viaHiddenA codeGrant.key.path))
#guard yields (.applyId .parameter) (viaHiddenA "Base.mrsk")
#guard missing (viaHiddenA "Base.mrsk") (.hypothesis ⟨codeGrant, [0]⟩)
#guard missing (viaHiddenA "Base.mrsk") (.transitive (hiddenA "Base.mrsk").source.key [0])
#guard yields (.keep .parameter) (program "p" {authorized with earlier :=
  [⟨codeGrant, "A", none, none, false⟩]})

private def atThree : Context :=
  {authorized with params := {authorized.params with level := 3}, grants := [⟨codeGrant, [3]⟩]}
private def shared (d : Decl) : Input :=
  program "p" {atThree with earlier := [⟨d, "A", none, none, false⟩]}

#guard yields (.keep .parameter) (shared codeGrant)
#guard fails .dependency (run (shared {codeGrant with body := .assumeCode (some .zero)}))
#guard fails .dependency (run (shared {codeGrant with names := ["other"]}))
#guard fails .dependency (run (shared {codeGrant with bounds := [.le u u]}))
#guard fails .dependency (run (shared {codeGrant with key := key "A" implicitSlot}))
#guard yields (.keep .parameter) (shared {codeGrant with
  key := {codeGrant.key with revision := "other"}, body := .assumeCode (some .zero)})

private def wrongCode : Decl := {codeGrant with body := .assumeCode (some .zero)}
private def authorizedBoth : Context :=
  {atThree with
    grants := [⟨codeGrant, [3]⟩, ⟨wrongCode, [3]⟩],
    earlier := [lib "id" ident, ⟨wrongCode, "A", none, none, false⟩]}

-- Separate instance checks can both succeed. Reusing one address for
-- the two different code bodies is invalid even with both permissions.
#guard (Instance.check [] codeGrant [3] 5 authorizedBoth.grants).toOption.map
  Instance.Result.recipe == some (.assumeCode 3)
#guard (Instance.check [] wrongCode [3] 5 authorizedBoth.grants).toOption.map
  Instance.Result.recipe == some (.assumeCode 0)
#guard fails .dependency (run (app "Lib.id.{3} p" authorizedBoth))
#guard yields (.applyId .parameter) (app "Lib.id.{3} p" {authorizedBoth with earlier :=
  [lib "id" ident, ⟨codeGrant, "A", none, none, false⟩]})

private theorem conflictingBody :
    fails .dependency (run (shared wrongCode)) = true := by decide +kernel

#print axioms conflictingBody
#print axioms Elaborates.origin_agrees
#print axioms Elaborates.grant_agrees

-- At the definition site two sections cannot both publish Lib.id.
-- Hiding one at the use site changes neither its origin nor its export.
private def competing (path : String) : Input :=
  let leafKey := {key "Lib.Two.id" implicitSlot with path := path}
  let leaf : Entry := ⟨{ident with key := leafKey}, "id", some "Lib", some "Two", false⟩
  let alias : Decl := {relay with
    key := key "Lib.One.id" implicitSlot,
    body := .use ⟨0, leafKey, [u]⟩}
  let visible : Entry := ⟨alias, "id", some "Lib", some "One", true⟩
  app "Lib.id.{0} x" {base with earlier := [visible, leaf]}

#guard fails .scope (run (competing "Lib.mrsk"))
#guard yields (.applyId .x) (competing "Different.mrsk")

-- An external code is a top-level export. Its public name also
-- conflicts with a section export of that same name in the same file.
private def obstruct (path : String) : Input :=
  let k := {key "S.A" implicitSlot with path := path}
  program "p" {authorized with earlier := [⟨{ident with key := k}, "A", none, some "S", false⟩]}

#guard fails .dependency (run (obstruct codeGrant.key.path))
#guard yields (.keep .parameter) (obstruct "Different.mrsk")

#print axioms Elaborates.unique_exports

-- Decreasing declaration positions are insufficient for an acyclic
-- import path. Re-entering Lib after a call in Aux must fail.
private def viaMiddle (middlePath lastPath : String) : Input :=
  let target : Decl := {ident with key := {ident.key with path := lastPath}}
  let midKey := {key "Aux.mid" implicitSlot with path := middlePath}
  let mid : Decl := {relay with key := midKey, body := .use ⟨0, target.key, [u]⟩}
  let first : Decl := {relay with body := .use ⟨0, midKey, [u]⟩}
  app "Lib.relay.{0} x" {base with earlier :=
    [lib "relay" first, ⟨mid, "mid", some "Aux", none, true⟩, lib "id" target]}

#guard yields (.applyId .x) (viaMiddle "Lib.mrsk" "Lib.mrsk")
#guard yields (.applyId .x) (viaMiddle "Aux.mrsk" "Base.mrsk")
#guard fails .dependency (run (viaMiddle "Aux.mrsk" "Lib.mrsk"))
#guard fails .dependency (run (viaMiddle "User.mrsk" "Base.mrsk"))
#guard fails .dependency (run (viaMiddle "Aux.mrsk" "User.mrsk"))

end RzkSource.C1.Section.Tests
