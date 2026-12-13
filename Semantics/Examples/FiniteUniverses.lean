import RzkCore.Restriction
import Semantics.HeightComparison
import Semantics.ImplicitCoercions
import Semantics.LowerCoherence
import Semantics.SectionValues

namespace Semantics

/-! ## Finite witness -/

-- A family of finite types can vary over its context. Each level classifies a finite
-- initial segment of the displayed types, and its code for a lower universe is distinct
-- from its lifted base-family codes.
private inductive FiniteType where
  | empty
  | unit
  | universe : Nat → FiniteType

private def FiniteType.carrier : FiniteType → Type
  | .empty => Empty
  | .unit => Unit
  | .universe i => Fin (i + 2)

private def FiniteType.encode : FiniteType → Nat
  | .empty => 0
  | .unit => 1
  | .universe i => i + 2

private def FiniteType.decode : Nat → FiniteType
  | 0 => .empty
  | 1 => .unit
  | i + 2 => .universe i

private theorem FiniteType.encode_decode (i : Nat) : (FiniteType.decode i).encode = i := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private theorem FiniteType.decode_encode (A : FiniteType) : FiniteType.decode A.encode = A := by
  cases A <;> rfl

private def finiteFamilies : SplitComprehensionCat where
  Ctx := Type
  Subst Γ Δ := Γ → Δ
  idSubst _ x := x
  compSubst τ σ x := τ (σ x)
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl
  Ty Γ := Γ → FiniteType
  TyHom A B := ∀ x, (A x).carrier → (B x).carrier
  idTyHom _ _ a := a
  compTyHom g f x a := g x (f x a)
  reindexTy σ A x := A (σ x)
  reindexTy_id _ := rfl
  reindexTy_comp _ _ _ := rfl
  ext _ A := Sigma fun x => (A x).carrier
  proj _ := Sigma.fst

private def finiteModel : CCTTWithShapes where
  toSplitComprehensionCat := finiteFamilies
  Shape _ := Unit
  Restrict A _ := A
  restrictForget A _ := finiteFamilies.idTyHom A
  reindexShape _ φ := φ
  reindexRestrict _ _ _ := rfl

private theorem sigma_transport {Δ : Type} {A : Δ → Type} (x : Sigma A) {y : Δ} (h : x.1 = y) :
    (⟨y, Eq.mp (congrArg A h) x.2⟩ : Sigma A) = x := by
  cases h
  rfl

private theorem square_lift_eq {Γ Δ : Type} (A : Δ → Type) (σ : Γ → Δ)
    (g : Sigma (fun x => A (σ x))) (δ : Γ) (f : Sigma A)
    (h : f.1 = σ δ) (hproj : g.1 = δ) (hmap : (⟨σ g.1, g.2⟩ : Sigma A) = f) :
    g = ⟨δ, Eq.mp (congrArg A h) f.2⟩ := by
  subst δ
  subst f
  cases g
  rfl

private def finiteSquare {Γ Δ : Type} (σ : Γ → Δ) (A : Δ → FiniteType) :
    ComprehensionSquare finiteFamilies σ A where
  map x := ⟨σ x.1, x.2⟩
  commutes := rfl
  lift δ f h := ⟨fun x => ⟨δ x, Eq.mp (congrArg (fun y => (A y).carrier)
    (show (f x).1 = σ (δ x) from congrFun h x)) (f x).2⟩, rfl, by
    funext x
    exact sigma_transport (f x) (congrFun h x)⟩
  lift_unique δ f h g hproj hmap := by
    funext x
    exact square_lift_eq (fun y => (A y).carrier) σ (g x) (δ x) (f x) (congrFun h x)
      (congrFun hproj x) (congrFun hmap x)

private def finiteComprehension : Comprehension finiteFamilies where
  square := finiteSquare
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap f x := ⟨x.1, f x.1 x.2⟩
  typeMap_proj _ := rfl
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

private def finiteUniverses (height : Nat) : StableUniverseStack finiteModel height where
  stack :=
    { univCode := fun i _ => .universe i.val
      liftCode := fun h _ a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.add_le_add_right h 2)⟩ }
  reindexType _ _ := rfl

private def finiteDecoded (height : Nat) : DecodedUniverses finiteModel finiteComprehension height where
  universes := finiteUniverses height
  Small := fun i A => ∀ x, (A x).encode < i.val + 2
  decode := fun _ a x => FiniteType.decode (a.val x).2.val
  decodeSmall := fun _ a x => by
    rw [FiniteType.encode_decode]
    exact (a.val x).2.isLt
  classify := fun _ A h => ⟨fun x => ⟨x, ⟨(A x).encode, h x⟩⟩, rfl⟩
  decode_classify _ A h := funext fun x => FiniteType.decode_encode (A x)
  lowerCode i j h := ⟨fun x => ⟨x, ⟨i.val + 2, Nat.add_lt_add_right h 2⟩⟩, rfl⟩
  decode_lowerCode _ _ _ := rfl
  reindex_lowerCode _ _ _ _ := rfl
  lift_id _ _ := rfl
  lift_comp _ _ _ := rfl
  decode_lift _ _ := rfl
  decode_reindex _ _ _ := rfl
  reindex_lift := by intros; rfl

private def twoUniverses := finiteDecoded 2

-- A first-stage family supports two distinct codes varying over a Boolean context.
private def varyingCode : twoUniverses.universes.Code Bool 0 :=
  ⟨fun b => ⟨b, if b then (1 : Fin 2) else (0 : Fin 2)⟩, rfl⟩

example : twoUniverses.decode 0 varyingCode true = .unit := rfl
example : twoUniverses.decode 0 varyingCode false = .empty := rfl

-- Taking either path after negating the base point gives the same chosen family.
example : twoUniverses.decode 1 (twoUniverses.universes.reindexCode finiteComprehension Bool.not
    (twoUniverses.universes.liftCode finiteComprehension (by decide : (0 : Fin 2).val ≤ 1)
      varyingCode)) false = .unit := rfl

example : twoUniverses.decode 1 (twoUniverses.lowerCode (Γ := Unit) 0 1 (by decide)) () =
    .universe 0 := rfl

example (j : Fin 2) : ¬ (1 : Fin 2).val < j.val :=
  DecodedUniverses.noLevelAboveTop rfl j

/-! ## Derived validity in the finite witness -/

private def testLimits : RzkCore.UniverseLimits := ⟨0, fun _ => 0, 2⟩

private def rawCtx : RzkCore.Context :=
  ⟨[], [], [(.id, .univ .zero), (.id, .univ .zero)]⟩

private def interpretedCtx : InterpretedContext finiteFamilies :=
  ⟨_, .extend (.extend (.base Unit) (fun _ => .universe 0)) (fun _ => .universe 0)⟩

private def modelExample : PartialInterpretation finiteModel testLimits where
  comprehension := finiteComprehension
  universes := twoUniverses
  interpCtx ctx := if ctx = rawCtx then some interpretedCtx else none
  interpType _ _ e :=
    if e = RzkCore.Expr.univ .zero then some (fun _ => .universe 0) else none
  interpOtherTerm _ _ _ _ := none
  interpCoercion _ _ _ _ _ := none

private theorem contextReady : modelExample.ContextReady rawCtx interpretedCtx := by
  let h := (RzkCore.PrincipalLevel.univ (Γ := []) RzkCore.Level.zero).universeType
    (limits := testLimits) ⟨trivial, by decide⟩
  let h' := (RzkCore.PrincipalLevel.univ (Γ := [(.id, .univ .zero)]) RzkCore.Level.zero).universeType
    (limits := testLimits) ⟨trivial, by decide⟩
  exact ⟨rfl, .boundedContext rfl (.cons (.cons .nil h) h'), rfl⟩

private def newestSection : Section finiteFamilies (Γ := interpretedCtx.1) (fun _ => .universe 0) :=
  ⟨fun x => ⟨x, x.2⟩, rfl⟩

private def olderSection : Section finiteFamilies (Γ := interpretedCtx.1) (fun _ => .universe 0) :=
  ⟨fun x => ⟨x, x.1.2⟩, rfl⟩

example : modelExample.Valid (.hasType rawCtx (.var 0) (.univ .zero)) :=
  modelExample.valid_variable contextReady rfl (a := newestSection) rfl

example : modelExample.Valid (.hasType rawCtx (.var 1) (.univ .zero)) :=
  modelExample.valid_variable contextReady rfl (a := olderSection) rfl

example : modelExample.Valid (.isType rawCtx (.univ .zero) (.succ .zero)) := by
  refine ⟨interpretedCtx, contextReady, (fun _ => .universe 0), rfl, trivial, (1 : Fin 2), rfl, ?_⟩
  intro _
  exact Nat.lt_succ_self 2

-- The two variables are different sections. They differ on the context point assigning
-- zero to the older variable and one to the newest variable.
example : ¬ modelExample.Valid (.convTerm rawCtx (.var 0) (.var 1) (.univ .zero)) := by
  intro h
  have heq := modelExample.term_eq_of_valid h (G := interpretedCtx) rfl rfl
    (a := newestSection) (b := olderSection) rfl rfl
  let x : interpretedCtx.1 := ⟨⟨(), (0 : Fin 2)⟩, (1 : Fin 2)⟩
  exact (by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun (a : Section finiteFamilies (Γ := interpretedCtx.1) (fun _ => .universe 0)) =>
      (a.val x).2) heq)

example : ¬ modelExample.Valid (.hasType rawCtx (.var 0) (.univ (.succ .zero))) := by
  intro h
  obtain ⟨G, A', hctx, ha, _⟩ := modelExample.section_of_valid h
  have heq := Option.some.inj (hctx.1.symm.trans (show modelExample.interpCtx rawCtx = some interpretedCtx from rfl))
  subst G
  change none = some A' at ha
  contradiction


/-! ## Two routes through a proper face, with an independently read source -/

namespace CoercionExample
open Implicit RzkCore

private abbrev Base := interpretedCtx.1
private def point (i : Fin 2) : Base := ⟨⟨(), (0 : Fin 2)⟩, i⟩
private def atPoint (i : Fin 2) : Unit → Base := fun _ => point i

private def constantCode (T : Type) (i : Fin 2) : twoUniverses.universes.Code T 0 :=
  ⟨fun t => ⟨t, i⟩, rfl⟩

-- The face is the locus where the newest variable is zero. At that locus
-- the section has to agree with the indicated constant value.
private def onFace (i : Fin 2) : Object twoUniverses Base where
  level := 0
  guard _ := True
  stable _ _ _ := trivial
  boundary {T} σ b := (∀ t, (σ t).2 = (0 : Fin 2)) ∧ b = constantCode T i

private abbrev low := onFace 0

private def varying : Family low where
  get σ _ := ⟨fun t => ⟨t, (σ t).2⟩, rfl⟩
  natural _ _ _ := rfl
  satisfies σ _ b hb := by
    rw [hb.2]
    apply Subtype.ext
    funext t
    exact Sigma.ext rfl (heq_of_eq (hb.1 t))

private def zeroFamily : Family low where
  get _ _ := constantCode _ 0
  natural _ _ _ := rfl
  satisfies _ _ _ hb := hb.2.symm

private abbrev high := (low.raise 1 (by decide)).free
private def liftFirst : Path low high :=
  .comp (forget _) (raise low 1 (by decide))
private def forgetFirst : Path low high :=
  .comp (freeRaise low 1 (by decide)) (forget low)

theorem twoRoutes : liftFirst.map = forgetFirst.map := square low 1 (by decide)

example : (((liftFirst.map varying).get (atPoint 0) trivial).val ()).2 = (0 : Fin 3) := rfl
example : (((forgetFirst.map varying).get (atPoint 1) trivial).val ()).2 = (1 : Fin 3) := rfl
example : (((liftFirst.map zeroFamily).get (atPoint 1) trivial).val ()).2 = (0 : Fin 3) := rfl
example : (liftFirst.map varying).pull (atPoint 0) =
    (forgetFirst.pull (atPoint 0)).map (varying.pull (atPoint 0)) := by
  rw [twoRoutes]
  exact forgetFirst.natural (atPoint 0) varying

-- Narrow to the actual zero face, retaining the constrained codomain only
-- where an argument can be supplied.
private def faceOnly : Object twoUniverses Base where
  level := 0
  guard σ := ∀ t, (σ t).2 = (0 : Fin 2)
  stable _ τ h t := h (τ t)
  boundary {T} _ b := b = constantCode T 0

private def shrink : Path low faceOnly :=
  narrow low faceOnly rfl (fun _ _ => trivial) (fun _ h _ e => ⟨h, e⟩)

example : (shrink.map varying).get (atPoint 0) (fun _ => rfl) = constantCode Unit 0 := rfl
example : ¬ faceOnly.guard (atPoint 1) := fun h => (by decide : (1 : Fin 2) ≠ 0) (h ())

-- A common forgetful target gives no invariant equality of boundary values.
example : (onFace 1).free = low.free := rfl
theorem forgettingIsDirectional : ¬ SameBoundary low low.free rfl := by
  intro inv
  exact (inv (atPoint 0) trivial trivial (constantCode Unit 0)).mp ⟨fun _ => rfl, rfl⟩

theorem distinctBoundary : ¬ Nonempty (Path low (onFace 1)) := by
  rintro ⟨s⟩
  have impossible := (s.map varying).satisfies (atPoint 0) trivial (constantCode Unit 1)
    ⟨fun _ => rfl, rfl⟩
  have forced := (s.normal varying (atPoint 0) trivial).symm.trans impossible
  exact (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun a : twoUniverses.universes.Code Unit 0 => (a.val ()).2) forced)

-- The independently typed earlier term supplies U₀ as the header in #557.
private def headerId : DeclarationId := ⟨"fixture", "1", "types", [], "small"⟩
private def rootId : DeclarationId := ⟨"fixture", "1", "client", [], "readNewest"⟩
private def header : Source.Entry := ⟨headerId, .univ .zero, .univ (.succ .zero)⟩
private def env : Source.Environment := ⟨rawCtx, ["x", "y"], [header], [], 2⟩
private def claim : Source.Claim := ⟨rootId, .imported headerId, .localName "x"⟩
private def submitted : Source.Submission := ⟨env, claim, env.key rootId, [env.reference header], [],
  .hasType rawCtx (.var 0) (.univ .zero)⟩

private theorem valid : env.Valid := by
  have ctx : Derivable env.limits (.isContext rawCtx) := .boundedContext rfl
    (.cons (.cons .nil ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩))
      ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩))
  refine ⟨ctx, rfl, by decide, ?_⟩
  intro row h
  have e : row = header := List.mem_singleton.mp h
  subst row
  exact .memberOfType (ctx.univForm (l := .zero) ⟨trivial, by decide⟩)

private theorem interpreted :
    Denotes (env := env) modelExample interpretedCtx varying submitted :=
  ⟨contextReady, trivial, .var 0, .univ .zero, rfl, rfl, rfl⟩

theorem fromParsedClaim :
    Source.Corresponds env claim submitted ∧ modelExample.Valid submitted.goal ∧
    liftFirst.map varying = forgetFirst.map varying := by
  have typed : Derivable env.limits submitted.goal :=
    .var (i := 0) (A := .univ .zero) valid.context rfl
  exact source_coherent (env := env) (ok := valid) (src := claim)
    (sub := submitted) (sub' := submitted) rfl rfl typed interpreted interpreted liftFirst forgetFirst

example : Source.binds valid {claim with body := .localName "y"} submitted = false := by rfl

end CoercionExample

/-! ## One variable, three distinct expected types

Over (A : U₀, x : A), the older variable can be used at U₀, at U₁,
and at U₀[⊤ ↦ A]. This is a local witness. The singleton below models
this particular boundary, not a restriction operation on all finite families.
-/

namespace Retyping

open RzkCore

-- Unit and code 1 deliberately have the same value for this singleton.
-- This encoding is faithful within a fiber. It can give extra semantic
-- readings across fibers, so validity here does not reflect derivability.
private def elem : (T : FiniteType) → T.carrier → Nat
  | .empty, x => nomatch x
  | .unit, _ => 1
  | .universe _, i => i.val

private theorem elem_inj (T : FiniteType) (a b : T.carrier)
    (h : elem T a = elem T b) : a = b := by
  cases T with
  | empty => exact nomatch a
  | unit => exact @Subsingleton.elim Unit _ a b
  | «universe» _ => exact Fin.ext h

private theorem point_ext {Γ : Type} {T : Γ → FiniteType}
    (a b : Sigma fun x => (T x).carrier) (base : a.1 = b.1)
    (h : elem _ a.2 = elem _ b.2) : a = b := by
  rcases a with ⟨x, a⟩
  rcases b with ⟨y, b⟩
  change x = y at base
  subst y
  exact congrArg (Sigma.mk x) (elem_inj (T x) a b h)

private def values : SectionValues finiteComprehension where
  Value Γ := Γ → Nat
  pull σ v x := v (σ x)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  encode a x := elem _ (a.val x).2
  faithful := by
    intro Γ T a b e
    apply Subtype.ext
    funext x
    exact point_ext (T := T) (a.val x) (b.val x)
      ((congrFun a.property x).trans (congrFun b.property x).symm) (congrFun e x)
  natural := by
    intro Γ Δ σ T a
    funext x
    exact congrArg (fun z : Sigma fun y => (T y).carrier => elem _ z.2)
      (congrFun (finiteComprehension.pair_reindex σ a) x)

private def ctx : Context := ⟨[], [], [(.id, .var 0), (.id, .univ .zero)]⟩
private def low : Expr := .univ .zero
private def high : Expr := .univ (.succ .zero)
private def self : Expr := .restrict low .top (.var 1)

private def G : InterpretedContext finiteFamilies :=
  ⟨_, .extend (.extend (.base Unit) (fun _ => .universe 0))
    (fun x => FiniteType.decode x.2.val)⟩

private def point : G.1 := ⟨⟨(), (1 : Fin 2)⟩, ()⟩

private def interp (V : SectionValues finiteComprehension) :
    PartialInterpretation finiteModel testLimits where
  comprehension := finiteComprehension
  universes := twoUniverses
  values := V
  interpCtx c := if c = ctx then some G else none
  interpType _ _ e :=
    if e = low then some (fun _ => .universe 0)
    else if e = high then some (fun _ => .universe 1)
    else if e = self then some (fun _ => .unit)
    else none
  interpOtherTerm _ _ _ _ := none
  interpCoercion _ _ _ _ _ := none

private def I := interp values
private def exactLookup := interp (.tagged finiteComprehension)

private theorem z : testLimits.Allows .zero := ⟨trivial, by decide⟩
private theorem s : testLimits.Allows (.succ .zero) := ⟨trivial, by decide⟩

private theorem checked : Derivable testLimits (.isContext ctx) :=
  .boundedContext rfl (.cons (.cons .nil ((PrincipalLevel.univ _).universeType s))
    ((PrincipalLevel.var rfl).universeType z))

private theorem ready (V : SectionValues finiteComprehension) : (interp V).ContextReady ctx G :=
  ⟨rfl, checked, rfl⟩

private theorem lower : Derivable testLimits (.hasType ctx (.var 1) low) :=
  .universeMember checked ((PrincipalLevel.var rfl).universeType z)

example : Derivable testLimits (.hasType ctx (.var 1) high) :=
  .universeMember checked (((PrincipalLevel.var (i := 1) (l := .zero) rfl).universeType z).lift s
    (by decide))

example : Derivable testLimits (.hasType ctx (.var 1) self) :=
  .restrictSelf (.typeForm checked ((PrincipalLevel.univ .zero).universeType s)) lower rfl

private def a : twoUniverses.universes.Code G.1 0 := ⟨fun x => ⟨x, x.1.2⟩, rfl⟩

private theorem principal : I.Typed ctx G (.var 1) low a := ⟨ready values, rfl, rfl⟩

private theorem raised : I.Typed ctx G (.var 1) high
    (twoUniverses.universes.liftCode finiteComprehension (i := 0) (j := 1) (by decide) a) := by
  apply (I.evaluates_var ctx G 1).lift (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩)
    (a := a) (by decide) principal (B := high) rfl
  intro b
  rfl

example : I.Valid (.hasType ctx (.var 1) low) ∧ I.Valid (.hasType ctx (.var 1) high) :=
  ⟨principal.valid, raised.valid⟩

-- Exact lookup still realizes the lower judgment. At the higher level
-- both types are interpreted, but their names at the inhabited point differ.
example : exactLookup.Valid (.hasType ctx (.var 1) low) :=
  exactLookup.valid_variable (ready _) rfl (a := a) rfl

private theorem distinct :
    (twoUniverses.universes.stack.univCode (Γ := G.1) 0) ≠
      twoUniverses.universes.stack.univCode (Γ := G.1) 1 := by
  intro h
  have bad : FiniteType.universe 0 = .universe 1 := congrFun h point
  exact Nat.zero_ne_one (FiniteType.universe.inj bad)

example : ¬ exactLookup.Valid (.hasType ctx (.var 1) high) := by
  intro h
  obtain ⟨H, T, hc, ht, b, hb⟩ := exactLookup.section_of_valid h
  have g : H = G := Option.some.inj (hc.1.symm.trans (ready _).1)
  subst H
  have t : T = twoUniverses.universes.stack.univCode 1 := Option.some.inj ht.symm
  subst T
  change some (⟨_, a⟩ : InterpretedTerm finiteFamilies G.1) = some ⟨_, b⟩ at hb
  exact distinct (congrArg Sigma.fst (Option.some.inj hb))

-- The second component witnesses that the older code names an inhabited type.
private theorem onlyUnit (x : G.1) : x.1.2 = (1 : Fin 2) := by
  rcases x with ⟨⟨_, ⟨k, hk⟩⟩, b⟩
  cases k with
  | zero => exact nomatch (show Empty from b)
  | succ k =>
    apply Fin.ext
    change k.succ = 1
    change k.succ < 2 at hk
    omega

private def singleton : finiteFamilies.Ty G.1 := fun _ => .unit
private def witness : Section finiteFamilies singleton := ⟨fun x => ⟨x, ()⟩, rfl⟩

private def forget : finiteFamilies.TyHom singleton (twoUniverses.universes.stack.univCode 0) :=
  fun _ _ => (1 : Fin 2)

private theorem forgetPreserves : values.Preserves forget := fun _ => rfl

private theorem boundary : finiteComprehension.mapSection forget witness = a := by
  apply Subtype.ext
  funext x
  exact congrArg (fun y => (⟨x, y⟩ : Sigma fun _ : G.1 => Fin 2)) (onlyUnit x).symm

example : I.Valid (.hasType ctx (.var 1) self) :=
  ((I.evaluates_var ctx G 1).restrict principal (B := self) rfl
    forgetPreserves witness boundary).valid

-- Changing the boundary to the other code cannot be justified by the
-- mere existence of an inclusion from a singleton into the same universe.
private def wrong : finiteFamilies.TyHom singleton (twoUniverses.universes.stack.univCode 0) :=
  fun _ _ => (0 : Fin 2)

example : ¬ values.Preserves wrong := by
  intro h
  exact (by decide : (0 : Nat) ≠ 1) (congrFun (h witness) point)

example : ¬ I.TermDenotes ctx G (twoUniverses.universes.stack.univCode 0)
    (.var 1) (finiteComprehension.mapSection wrong witness) := by
  intro h
  exact (by decide : (1 : Nat) ≠ 0) (congrFun (Option.some.inj h) point)

-- Non-variables use the same partial value at both expected types. The code
-- for U₀ is 2. It fits in U₁ but cannot be represented in U₀.
private def eval : I.OtherValues := fun _ _ e =>
  if e = low then some (fun _ => 2)
  else if e = .var 2 then some (fun _ => 1) else none

private noncomputable def J := I.withEvaluator eval

example : J.Valid (.hasType ctx low high) :=
  ⟨G, ready values, _, rfl, twoUniverses.lowerCode 0 1 (by decide),
    ((I.evaluates_withEvaluator eval ctx G low).factor _).mpr rfl⟩

example : ¬ J.Valid (.hasType ctx low low) := by
  intro h
  obtain ⟨H, T, hc, ht, b, hb⟩ := J.section_of_valid h
  have g : H = G := Option.some.inj (hc.1.symm.trans (ready values).1)
  subst H
  have t : T = twoUniverses.universes.stack.univCode 0 := Option.some.inj ht.symm
  subst T
  have e := ((I.evaluates_withEvaluator eval ctx G low).factor b).mp hb
  have impossible : 2 = (b.val point).2.val := congrFun (Option.some.inj e) point
  exact (Nat.ne_of_lt (b.val point).2.isLt) impossible.symm

-- Even though the evaluator returns no value at index 1, the actual
-- lookup is used. Conversely its proposed value at index 2 is ignored.
example : J.Valid (.hasType ctx (.var 1) high) :=
  ⟨G, ready values, _, rfl, _, raised.term⟩

example : ¬ J.Valid (.hasType ctx (.var 2) high) := by
  intro h
  obtain ⟨H, T, hc, _, b, hb⟩ := J.section_of_valid h
  have g : H = G := Option.some.inj (hc.1.symm.trans (ready values).1)
  subst H
  change none = some (J.values.encode b) at hb
  contradiction

-- The two positive typings in U₁ do not identify their different codes.
example : ¬ J.Valid (.termEq ctx (.var 1) low high) := by
  intro h
  let u := twoUniverses.lowerCode (Γ := G.1) 0 1 (by decide)
  let v := twoUniverses.universes.liftCode finiteComprehension (i := 0) (j := 1) (by decide) a
  have hv : J.Typed ctx G (.var 1) high v := ⟨ready values, rfl, raised.term⟩
  have hu : J.Typed ctx G low high u :=
    ⟨ready values, rfl, ((I.evaluates_withEvaluator eval ctx G low).factor u).mpr rfl⟩
  exact (by decide : (1 : Fin 3) ≠ 2)
    (congrArg (fun w : twoUniverses.universes.Code G.1 1 => (w.val point).2) (hv.same hu h))

-- Use the very same varying family and both routes from the guarded
-- example. Recover the lifted section as a typing of the newest variable.
private def K : PartialInterpretation finiteModel testLimits :=
  { I with interpCtx := modelExample.interpCtx }

private theorem viaPath (p : Implicit.Path CoercionExample.low CoercionExample.high) :
    K.Typed rawCtx interpretedCtx (.var 0) high
      ((p.map CoercionExample.varying).get (finiteFamilies.idSubst _) trivial) := by
  apply (K.evaluates_var rawCtx interpretedCtx 0).path
    (D := CoercionExample.low) (F := CoercionExample.high) (A := low)
    p CoercionExample.varying trivial
  · exact ⟨contextReady, rfl, rfl⟩
  · rfl
  · intro b
    rfl

example : K.Valid (.hasType rawCtx (.var 0) high) ∧ K.Valid (.termEq rawCtx (.var 0) (.var 0) high) :=
  ⟨(viaPath CoercionExample.liftFirst).valid,
    (viaPath CoercionExample.liftFirst).equality (viaPath CoercionExample.forgetFirst)
      (by rw [CoercionExample.twoRoutes])⟩

end Retyping

/-! ## Substitution in a proper prefix -/

namespace PrefixExample

open RzkCore

private def tallLimits : UniverseLimits := { testLimits with height := 3 }
private theorem proper : testLimits.height < tallLimits.height := by decide
private theorem fits : testLimits.height ≤ tallLimits.height := Nat.le_of_lt proper

private def tallUniverses := finiteDecoded 3
private def shortUniverses := tallUniverses.prefix (n := 2) fits

-- Extend the two-variable context by the universe named by the lower code.
-- The generic section names a family over this extension. Substituting the
-- older variable pulls back that family along its section of U₀.
private def lowerTy : finiteFamilies.Ty interpretedCtx.1 :=
  shortUniverses.decode 1 (shortUniverses.lowerCode 0 1 (by decide))

private def substitutedCode : shortUniverses.universes.Code interpretedCtx.1 0 :=
  shortUniverses.universes.reindexCode finiteComprehension (i := 0) olderSection.val
    (finiteComprehension.generic lowerTy)

private def substitutedFamily := shortUniverses.decode 0 substitutedCode

example : substitutedFamily ⟨⟨(), (0 : Fin 2)⟩, (1 : Fin 2)⟩ = .empty := rfl
example : substitutedFamily ⟨⟨(), (1 : Fin 2)⟩, (0 : Fin 2)⟩ = .unit := rfl

private def tall : PartialInterpretation finiteModel tallLimits where
  comprehension := finiteComprehension
  universes := tallUniverses
  interpCtx := modelExample.interpCtx
  interpType _ G e :=
    if e = .var 1 then (G.2.lookup finiteComprehension 1).map fun t x =>
      let p := t.2.val x
      FiniteType.decode (Retyping.elem (t.1 p.1) p.2)
    else if e = .univ .zero then some (fun _ => .universe 0)
    else if e = .univ (.succ .zero) then some (fun _ => .universe 1) else none
  interpOtherTerm _ _ _ _ := none
  interpCoercion _ _ _ _ _ := none

private def short : PartialInterpretation finiteModel testLimits := tall.prefix fits

example : short.interpType rawCtx interpretedCtx (.univ .zero) = some lowerTy := rfl

private theorem substituted : Derivable testLimits (.isType rawCtx (.var 1) .zero) := by
  have ctx := contextReady.2.1
  have arg : Derivable testLimits (.hasType rawCtx (.var 1) (.univ .zero)) :=
    .var (i := 1) (A := .univ .zero) ctx rfl
  have ext : Derivable testLimits (.isContext (rawCtx.withTerm (.univ .zero))) :=
    .extendContext ctx (ctx.univForm (l := .zero) ⟨trivial, by decide⟩) rfl
  have family : Derivable testLimits (.isType (rawCtx.withTerm (.univ .zero)) (.var 0) .zero) :=
    .typeForm ext ((PrincipalLevel.var rfl).universeType ⟨trivial, by decide⟩)
  exact family.substTerm (CheckedTermSubst.single arg rfl)

example : short.Valid (.isType rawCtx (.var 1) .zero) ∧ tall.Valid (.isType rawCtx (.var 1) .zero) := by
  have h : short.Valid (.isType rawCtx (.var 1) .zero) :=
    ⟨interpretedCtx, contextReady, substitutedFamily, rfl, trivial, (0 : Fin 2), rfl,
      shortUniverses.decodeSmall 0 substitutedCode⟩
  exact ⟨h, (tall.valid_prefix_iff fits substituted).mp h⟩

private def highFormation : Judgment := .isType rawCtx (.univ (.succ .zero)) (.succ (.succ .zero))

example : tall.Valid highFormation ∧ ¬ short.Valid highFormation ∧
    ¬ Derivable testLimits highFormation := by
  have tallReady : tall.ContextReady rawCtx interpretedCtx :=
    ⟨rfl, contextReady.2.1.raiseHeight fits, rfl⟩
  refine ⟨⟨interpretedCtx, tallReady, (fun _ => .universe 1), rfl, trivial, (2 : Fin 3), rfl,
    tallUniverses.decodeSmall 2 (tallUniverses.lowerCode 1 2 (by decide))⟩, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, i, hi, _⟩
    change i.val = 2 at hi
    have bound : i.val < 2 := i.isLt
    rw [hi] at bound
    exact (Nat.lt_irrefl 2) bound
  · intro d
    exact (Nat.lt_irrefl 2) d.formationAllows.2

end PrefixExample

/-! ## Distinct names of the same lower universe -/

namespace LowerCodeExample

-- Codes 0 and 1 name the base families. Each even code from 2 onwards
-- shares its decoding with the following odd code.
private def canonical (n : Nat) : Nat := if n < 2 then n else 2 * (n / 2)

private theorem canonical_le (n : Nat) : canonical n ≤ n := by
  unfold canonical
  split <;> omega

private theorem canonical_idem (n : Nat) : canonical (canonical n) = canonical n := by
  by_cases h : n < 2
  · simp [canonical, h]
  · rw [show canonical n = 2 * (n / 2) from ite_eq_right h]
    unfold canonical
    split <;> omega

private def lowerName (i j : Nat) : Nat := if i + 1 = j then 2 * i + 3 else 2 * i + 2

private theorem canonical_lowerName (i j : Nat) : canonical (lowerName i j) = 2 * i + 2 := by
  unfold lowerName
  split <;> unfold canonical <;> split <;> omega

private def duplicateUniverses (height : Nat) : StableUniverseStack finiteModel height where
  stack := {
    univCode := fun i _ => .universe (2 * i.val)
    liftCode := fun h _ a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (by omega)⟩ }
  reindexType _ _ := rfl

private def duplicateDecoded (height : Nat) : DecodedUniverses finiteModel finiteComprehension height where
  universes := duplicateUniverses height
  Small := fun i A => ∀ x, (A x).encode < 2 * i.val + 2 ∧ canonical (A x).encode = (A x).encode
  decode := fun _ a x => FiniteType.decode (canonical (a.val x).2.val)
  decodeSmall := fun _ a x => by
    rw [FiniteType.encode_decode]
    exact ⟨Nat.lt_of_le_of_lt (canonical_le _) (a.val x).2.isLt, canonical_idem _⟩
  classify := fun _ A h => ⟨fun x => ⟨x, ⟨(A x).encode, (h x).1⟩⟩, rfl⟩
  decode_classify _ A h := funext fun x => by
    change FiniteType.decode (canonical (A x).encode) = A x
    rw [(h x).2, FiniteType.decode_encode]
  lowerCode i j h := ⟨fun x => ⟨x, ⟨lowerName i.val j.val, by unfold lowerName; split <;> omega⟩⟩, rfl⟩
  decode_lowerCode i j _ := funext fun _ => by
    change FiniteType.decode (canonical (lowerName i.val j.val)) = .universe (2 * i.val)
    rw [canonical_lowerName]
    rfl
  reindex_lowerCode _ _ _ _ := rfl
  lift_id _ _ := rfl
  lift_comp _ _ _ := rfl
  decode_lift _ _ := rfl
  decode_reindex _ _ _ := rfl
  reindex_lift := by intros; rfl

private def tall := duplicateDecoded 4
private theorem fits : 3 ≤ 4 := by decide
private def short := tall.prefix fits

private def direct : short.universes.Code Unit 2 := short.lowerCode 0 2 (by decide)
private def lifted : short.universes.Code Unit 2 :=
  short.universes.liftCode finiteComprehension (i := 1) (by decide) (short.lowerCode 0 1 (by decide))

example : short.decode 2 direct = short.decode 2 lifted :=
  (short.decode_lowerCode (Γ := Unit) 0 2 (by decide)).trans
    (short.decode_viaSuccessor (Γ := Unit) (i := 0) (j := 2) (by decide)).symm

private def family : finiteModel.Ty (finiteModel.ext Unit (short.universes.stack.univCode 2)) :=
  fun x => if x.2.val = 2 then .empty else .unit

private def substitute (a : short.universes.Code Unit 2) : finiteFamilies.Ty Unit :=
  finiteFamilies.reindexTy a.val family

example : substitute direct () = .empty := rfl
example : substitute lifted () = .unit := rfl

private theorem distinct : lifted ≠ direct := by
  intro h
  exact FiniteType.noConfusion (congrArg (fun a => substitute a ()) h : FiniteType.unit = .empty)

example : ¬ short.CoherentLower := by
  intro h
  exact distinct (h (Γ := Unit) (i := 0) (j := 1) (k := 2) (by decide) (by decide))

private def repairedDirect : short.universes.Code Unit 2 :=
  short.normalizeLower.lowerCode 0 2 (by decide)

private def repairedLifted : short.universes.Code Unit 2 :=
  short.normalizeLower.universes.liftCode finiteComprehension (i := 1) (by decide)
    (short.normalizeLower.lowerCode 0 1 (by decide))

example : repairedLifted = repairedDirect :=
  short.normalizeLower_coherent (Γ := Unit) (i := 0) (j := 1) (k := 2) (by decide) (by decide)

example : substitute repairedLifted = substitute repairedDirect := by
  change finiteModel.reindexTy repairedLifted.val family = finiteModel.reindexTy repairedDirect.val family
  exact DecodedUniverses.CoherentLower.subst (U := short.normalizeLower) (Γ := Unit)
    (i := 0) (j := 1) (k := 2) short.normalizeLower_coherent (by decide) (by decide) family

example : substitute repairedDirect () = .unit := rfl

example : short.normalizeLower = tall.normalizeLower.prefix fits := tall.normalizeLower_prefix fits

end LowerCodeExample
end Semantics
