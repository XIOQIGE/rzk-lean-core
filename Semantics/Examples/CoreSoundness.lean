import Semantics.CoreSoundness
import Semantics.Examples.HorizontalInterval
import RzkCore.Restriction
import RzkCore.ShapePoints

/-!
# A consistency check for the integration hypotheses

The ordinary category is terminal. Cube assignments still distinguish the
two endpoints of the actual horizontal interval. We use its degree (0,0).
For nonconstant ordinary sections see Examples.DependentTypes. This small
example is not a construction of Reedy classifiers.
-/

namespace Semantics.Examples.Initial

open RzkCore Semantics.Initial ShapeContexts

private abbrev H := horizontalInterval
private abbrev Pt := Value (H.diagram.obj 0 0)
private abbrev Assignment := Nat → Pt

private def ops : Operations where
  V := Unit
  Point := Pt
  mem := fun _ _ => True
  univ := fun _ => ()
  unitType := ()
  star := ()
  pi := fun _ _ => ()
  sigma := fun _ _ => ()
  lam := fun _ _ => ()
  app := fun _ _ => ()
  pair := fun _ _ => ()
  fst := fun _ => ()
  snd := fun _ => ()
  path := fun _ _ _ => ()
  refl := fun _ => ()
  ordinary := fun _ => True
  shaped := fun _ => True
  admissible := fun _ => True
  elim := fun _ _ _ _ _ _ => ()
  inside := fun J r => r.HasSort J
  prod := fun _ _ => ()
  abstractShape := fun _ _ => ()
  atPoint := fun _ _ => ()
  restrict := fun _ _ _ => ()
  glue := fun _ _ _ _ => ()

private theorem laws (n : Nat) : ops.Laws n where
  lower := by intros; exact True.intro
  lift := by intros; exact True.intro
  unitSmall := by intros; exact True.intro
  unitMem := True.intro
  unitUnique := by intros; rfl
  piSmall := by intros; exact True.intro
  piExt := by intros; rfl
  introPi := by intros; exact True.intro
  applyPi := by intros; exact True.intro
  beta := by intros; rfl
  lamExt := by intros; rfl
  sigmaSmall := by intros; exact True.intro
  sigmaExt := by intros; rfl
  pairMem := by intros; exact True.intro
  first := by intros; exact True.intro
  second := by intros; exact True.intro
  firstBeta := by intros; rfl
  secondBeta := by intros; rfl
  pathSmall := by intros; exact True.intro
  reflexive := by intros; exact True.intro
  inductionPath := by intros; exact True.intro
  computePath := by intros; rfl
  prodSmall := by intros; exact True.intro
  prodExt := by intros; rfl
  introShape := by intros; exact True.intro
  applyShape := by intros; exact True.intro
  shapeBeta := by intros; rfl
  restrictSmall := by intros; exact True.intro
  restrictMem := by intros; exact ⟨fun _ => ⟨trivial, fun _ => rfl⟩, fun _ => trivial⟩
  restrictExt := by intros; rfl
  glueMem := by intros; exact True.intro
  glueLeft := by intros; rfl
  glueRight := by intros; rfl

private def sat (Γ : Context) (ρ : Assignment) : Prop :=
  (∀ i, (ρ i).HasSort (Γ.cubes[i]?.getD .unit)) ∧ ∀ ψ ∈ Γ.topes, holds H ρ ψ

private def cons (ρ : Assignment) (r : Pt) : Assignment
  | 0 => r
  | i + 1 => ρ i

private theorem commute {Ξ Ξ'} (σ : CubeSubst Ξ' Ξ) (ρ ρ' : Assignment)
    (e : ∀ i, eval H ρ' (σ.apply i) = ρ i) (φ : Tope) :
    holds H ρ' (φ.subst σ) ↔ holds H ρ φ := by
  have h (t : CubeTerm) : eval H ρ' (t.subst σ) = eval H ρ t := by
    induction t <;> simp_all only [CubeTerm.subst, eval]
  induction φ <;> simp_all only [Tope.subst, holds]

private def evaluation (L : UniverseLimits) : Evaluation ops L where
  Env := Assignment
  sat := sat
  val _ _ := ()
  put ρ _ := ρ
  add := cons
  holds := holds H
  point := eval H
  lookup := by intros; exact True.intro
  extend h _ := h
  face h hp := ⟨h.1, by
    intro ψ hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp
    · exact h.2 ψ hm⟩
  guard := by
    intro Γ ρ r J φ s h
    constructor
    · intro i
      cases i with
      | zero => exact h.1
      | succ i => exact s.1 i
    · intro ψ hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h.2
      obtain ⟨θ, ht, rfl⟩ := List.mem_map.mp hm
      exact (commute (CubeSubst.weaken J Γ.cubes) ρ (cons ρ r) (fun _ => rfl) θ).mpr (s.2 θ ht)
  sorted h s := eval_hasSort H ⟨_, h.1⟩ s
  entails h ent := entails_sound H ent ⟨_, h.1⟩ h.2
  empty := fun h => h
  cover h := h
  newest := by intros; rfl
  weaken := by intros; rfl
  single := by intros; rfl
  pathSub := by intros; rfl
  cubeSub := by intros; rfl
  guardSub := by
    intro ρ Ξ r J s φ
    apply commute
    intro i
    cases i <;> rfl
  universeVal := by intros; rfl
  unitTypeVal := by intros; rfl
  starVal := by intros; rfl
  piVal := by intros; rfl
  lamVal := by intros; rfl
  appVal := by intros; rfl
  sigmaVal := by intros; rfl
  pairVal := by intros; rfl
  fstVal := by intros; rfl
  sndVal := by intros; rfl
  pathVal := by intros; rfl
  reflVal := by intros; rfl
  family _ _ := trivial
  shapeFamily _ _ := trivial
  motive _ _ := trivial
  elimVal := by intros; rfl
  prodVal := by intros; rfl
  absVal := by intros; rfl
  atVal := by intros; rfl
  restrictVal := by intros; rfl
  coerceVal := by intros; rfl
  glueVal := by intros; rfl

private def model : CCTTWithShapes where
  Ctx := Unit
  Subst _ _ := Unit
  idSubst _ := ()
  compSubst _ _ := ()
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl
  Ty _ := Unit
  TyHom _ _ := Unit
  idTyHom _ := ()
  compTyHom _ _ := ()
  reindexTy _ _ := ()
  reindexTy_id _ := rfl
  reindexTy_comp _ _ _ := rfl
  ext _ _ := ()
  proj _ := ()
  Shape _ := Unit
  Restrict _ _ := ()
  restrictForget _ _ := ()
  reindexShape _ _ := ()
  reindexRestrict _ _ _ := rfl

private def comp : Comprehension model.toSplitComprehensionCat where
  square _ _ := {
    map := ()
    commutes := rfl
    lift := fun _ _ _ => ⟨(), rfl, rfl⟩
    lift_unique := by intros; rfl }
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap _ := ()
  typeMap_proj _ := rfl
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

private def decoded (n : Nat) : DecodedUniverses model comp n where
  universes := {
    stack := { univCode := fun _ => (), liftCode := fun _ => () }
    reindexType := by intros; rfl }
  Small _ _ := True
  decode _ _ := ()
  decodeSmall _ _ := trivial
  classify _ _ _ := ⟨(), rfl⟩
  decode_classify _ _ _ := rfl
  lowerCode _ _ _ := ⟨(), rfl⟩
  decode_lowerCode _ _ _ := rfl
  reindex_lowerCode := by intros; rfl
  lift_id _ _ := rfl
  lift_comp _ _ _ := rfl
  decode_lift _ _ := rfl
  decode_reindex _ _ _ := rfl
  reindex_lift := by intros; rfl

private def tel : Nat → InterpretedTelescope model.toSplitComprehensionCat ()
  | 0 => InterpretedTelescope.base (M := model.toSplitComprehensionCat) ()
  | n + 1 => InterpretedTelescope.extend (M := model.toSplitComprehensionCat) (tel n) ()

private theorem depth (n : Nat) : (tel n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private def interp (L : UniverseLimits) : PartialInterpretation model L where
  comprehension := comp
  universes := decoded L.height
  interpCtx Γ := some ⟨(), tel Γ.types.length⟩
  interpType _ _ _ := some ()
  interpOtherTerm _ _ _ _ := some ⟨(), rfl⟩
  interpCoercion _ _ _ _ _ := some ()

private def presentation (L : UniverseLimits) : Presentation (interp L) (evaluation L) where
  ctx Γ := ⟨(), tel Γ.types.length⟩
  depth Γ := depth Γ.types.length
  context _ _ := rfl
  ty _ _ := ()
  value _ _ := ⟨(), ⟨(), rfl⟩⟩
  types _ _ := rfl
  realize _ _ _ := ⟨⟨(), rfl⟩, rfl⟩
  classifier _ _ := rfl
  decode _ _ _ _ := rfl
  read Γ i hi := by
    have lt : i < (tel Γ.types.length).depth := (depth _).symm ▸ hi
    obtain ⟨t, ht⟩ := (tel Γ.types.length).lookup_exists comp lt
    change ((tel Γ.types.length).lookup comp i).map _ = _
    rw [ht]
    rfl
  other _ _ _ _ := rfl
  inclusion _ _ _ := ()
  preserve _ _ _ _ := rfl
  coercion _ _ _ _ := rfl

private theorem comparison (L : UniverseLimits) : ProductComparison (evaluation L) where
  sigma := by intros; rfl
  pi := by intros; rfl
  shape := by intros; rfl
  pointEq := by
    intro Γ ρ r t J _ _ _ h
    change holds H ρ (.eq r t) at h
    exact h
  point := by intros; rfl
  weaken := by intros; rfl

theorem allRules (L : UniverseLimits) : IsSoundModel (interp L) :=
  (presentation L).sound (laws L.height) (comparison L)

/-- Guarded comparisons hold with horizontal interval assignments and terminal ordinary values. -/
theorem guardedComparison {L : UniverseLimits} {c : FullVerify.ShapePoints.Comparison}
    (ok : c.Valid L) : (interp L).Valid c.termEqJudgment :=
  allRules L ok.termEq

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private theorem low : L.Allows .zero := ⟨trivial, by decide⟩
private theorem high : L.Allows (.succ .zero) := ⟨trivial, by decide⟩
private def emptyCtx : Context := ⟨[], [], []⟩
private theorem base : CheckedContext L emptyCtx := .boundedContext rfl .nil
private def U := Expr.univ .zero
private def X := Expr.var 0
private def B := Expr.pi X (.var 1)
private def identity := Expr.lam X (.var 0)
private def applied := Expr.app (.lam U identity) .unitType

/-- Apply the polymorphic identity to Unit. The codomain mentions the
classifier variable twice, including under the second binder. -/
private theorem application :
    Derivable L (.hasType emptyCtx applied (.pi .unitType .unitType)) := by
  have hu := Derivable.univForm base high
  have g : CheckedContext L (emptyCtx.withTerm U) := .extendContext base hu rfl
  have x : Derivable L (.isType (emptyCtx.withTerm U) X .zero) :=
    .typeOfMember (.var (i := 0) (A := U) g rfl) low
  have g' : CheckedContext L ((emptyCtx.withTerm U).withTerm X) := .extendContext g x rfl
  have x' : Derivable L (.isType ((emptyCtx.withTerm U).withTerm X) (.var 1) .zero) :=
    .typeOfMember (.var (i := 1) (A := U) g' rfl) low
  have b : Derivable L (.isType (emptyCtx.withTerm U) B (.max .zero .zero)) :=
    .piForm x x' ⟨⟨trivial, trivial⟩, by decide⟩
  have f : Derivable L (.hasType (emptyCtx.withTerm U) identity B) :=
    .piLam x x' (.var (i := 0) (A := X) g' rfl)
  exact Derivable.piApp (.piLam hu b f) (.memberOfType (.unitForm base low))

example : (interp L).Valid (.hasType emptyCtx applied (.pi .unitType .unitType)) :=
  allRules L application

/-- The same lookup supports two different classifier indices. -/
example : (interp L).Valid (.hasType (emptyCtx.withTerm U) X (.univ (.succ .zero))) :=
  allRules L (.memberLift (.var (i := 0) (A := U) (.extendContext base (.univForm base high) rfl)
    rfl) high (by decide))

private def φ : Tope := .eq (.var 0) .zero
private def ambient : Context := ⟨[.interval], [φ], []⟩
private def restricted := Expr.restrict .unitType φ .unit
private def Γ := ambient.withTerm restricted
private def forgotten := Expr.coerce (.lam restricted (.var 0)) .unitType (.var 0)
private theorem ambientOK : CheckedContext L ambient := .boundedContext rfl .nil
private theorem sectionOnFace :
    Derivable L (.hasType (ambient.withFace φ) .unit .unitType) :=
  .unitIntro (ambientOK.assumeFace rfl) low
private theorem g : CheckedContext L Γ :=
  .extendContext ambientOK (.restrictForm (.unitForm ambientOK low) sectionOnFace) rfl
private theorem underlying : Derivable L (.isType Γ .unitType .zero) := .unitForm g low
private theorem boundaryValue : Derivable L (.hasType (Γ.withFace φ) .unit .unitType) :=
  .unitIntro (g.assumeFace rfl) low
private theorem variableSection : Derivable L (.hasType Γ (.var 0) restricted) :=
  .var (i := 0) (A := restricted) g rfl
private theorem onFace : TopeEntails Γ.cubes Γ.topes φ := .assume (by simp [Γ, ambient, Context.withTerm])
private theorem equation : Derivable L (.convTerm Γ forgotten .unit .unitType) :=
  .restrictBoundary underlying boundaryValue variableSection onFace

/-- This face has a test assignment. The opposite endpoint is excluded. -/
private def endpoint (x : H.diagram.obj 0 0) : Assignment := cons (fun _ => .star) (.point x)
example : sat Γ (endpoint (H.zero 0 0)) := by
  constructor
  · intro i
    cases i with
    | zero => exact .point _
    | succ i => exact .star
  · intro ψ h
    obtain rfl : ψ = φ := List.mem_singleton.mp h
    rfl

example : ¬sat Γ (endpoint (H.one 0 0)) := by
  intro h
  have e : Value.point (H.one 0 0) = Value.point (H.zero 0 0) := h.2 φ (by exact .head _)
  exact H.zero_ne_one 0 0 (Value.point.inj e.symm)

example : (interp L).Valid (.convTerm Γ forgotten .unit .unitType) := allRules L equation

example : ∃ (m : model.TyHom (Γ := ()) () ())
    (s : Section model.toSplitComprehensionCat (Γ := ()) ()),
    (interp L).interpCoercion Γ ((presentation L).ctx Γ) () () (.lam restricted (.var 0)) =
        some m ∧
    (interp L).TermDenotes Γ ((presentation L).ctx Γ) () (.var 0) s ∧
    (interp L).TermDenotes Γ ((presentation L).ctx Γ) () forgotten (comp.mapSection m s) ∧
    (interp L).TermDenotes Γ ((presentation L).ctx Γ) () .unit (comp.mapSection m s) :=
  (presentation L).boundary (laws _) (comparison _) underlying boundaryValue variableSection onFace

private def change (Δ : Context) (σ : Expr → Expr) : (presentation L).Change Δ Γ σ where
  map := ()
  types _ _ := rfl
  values _ _ := rfl

private def atZero : CubeSubst [] Γ.cubes := .single (t := .zero) CubeTyping.zero
/-- Checked substitutions out of the empty telescope can differ at index
zero. Neither substitution induces a Change equation there. -/
private theorem vacuous (l : Level) :
    CheckedTermSubst L emptyCtx [] (fun _ => .univ l) where
  target := base
  scopeProof := by intro i hi; exact (Nat.not_lt_zero i hi).elim
  imageTyping := by intro i A h; simp [emptyCtx] at h

example : CheckedTermSubst L emptyCtx [] (fun _ => .univ .zero) ∧
    CheckedTermSubst L emptyCtx [] (fun _ => .univ (.succ .zero)) ∧
    ¬InRange emptyCtx (.var 0) ∧ InRange emptyCtx (.lam U (.var 0)) :=
  ⟨vacuous _, vacuous _, ⟨(by intro e; cases e), rfl⟩⟩

private def replace := TermSubst.single .unit

example : (presentation L).Pulled (change (Γ.substCube atZero) (Expr.substCube atZero))
    forgotten .unit .unitType :=
  (presentation L).pullCube (σ := atZero) _ (laws _) (comparison _) equation

example : (presentation L).Pulled (change (Γ.retype []) (Expr.substTerm Γ.cubes replace))
    forgotten .unit .unitType := by
  have h : Derivable L (.hasType ambient .unit restricted) :=
    .restrictSelf (.unitForm ambientOK low) (.unitIntro ambientOK low) rfl
  exact (presentation L).pullTerm (Δ := []) (τ := replace) _ (laws _) (comparison _) equation
    (CheckedTermSubst.single h rfl)

/-- Removing only non-variable evaluation invalidates the application. -/
private def undefinedTerm : PartialInterpretation model L :=
  { interp L with interpOtherTerm := fun _ _ _ _ => none }

example : ¬IsSoundModel undefinedTerm := by
  intro sound
  obtain ⟨_, _, _, _, _, h⟩ := sound application
  cases h

private def undefinedType : PartialInterpretation model L :=
  { interp L with interpType := fun _ _ _ => none }

example : ¬IsSoundModel undefinedType := by
  intro sound
  obtain ⟨_, _, _, h, _⟩ := sound application
  cases h

private def undefinedContext : PartialInterpretation model L :=
  { interp L with interpCtx := fun _ => none }

example : ¬IsSoundModel undefinedContext := by
  intro sound
  obtain ⟨_, h, _⟩ := sound base
  cases h

private def undefinedMap : PartialInterpretation model L :=
  { interp L with interpCoercion := fun _ _ _ _ _ => none }

private theorem forget :
    Derivable L (.subType ambient restricted .unitType (.lam restricted (.var 0))) :=
  .restrictForget (.restrictForm (.unitForm ambientOK low) sectionOnFace)

example : (interp L).Valid (.subType ambient restricted .unitType (.lam restricted (.var 0))) :=
  allRules L forget

example : ¬IsSoundModel undefinedMap := by
  intro sound
  obtain ⟨_, _, _, _, _, _, _, h⟩ := sound forget
  cases h

end Semantics.Examples.Initial
