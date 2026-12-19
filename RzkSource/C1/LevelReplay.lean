import RzkSource.C1.LevelPlan

/-!
# C1 subjects and explicit replay for one evaluated level plan

The domain of the checker is the resolved fragment of #2180. Its templates
describe the two object binders of Decl 0.1's id and pack, explicit changes
by one level, quotation of a universe, Unit, and external hypotheses. The
shape specification below is independent of the executable selection of a
template. A matched template still needs successful replay.
-/

namespace RzkSource.C1.Instance

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

inductive Recipe where
  | identity (u : Nat)
  | pack (u : Nat)
  | liftMap (u : Nat) (dir : Direction)
  | quoteU (u : Nat)
  | star
  | viaDecode
  | viaInsert (u : Nat) (reason : Reason)
  | assumeUnit
  | assumeCode (u : Nat)
  deriving DecidableEq, Repr

/-- The evaluated form licensed by a recipe. The two fields of pack have
levels u+1 and u. Its second term is x, with A substituted for the bound T. -/
def Recipe.written : Recipe → Body Nat
  | .identity u => .identity (some u) u u .value
  | .pack u => .pack (some u) u (some u) u .value
  | .liftMap u d => .liftMap (some u) u u d (some (d, u))
  | .quoteU u => .quoteU (some u) (some (u + 1)) (u + 1)
  | .star => .star
  | .viaDecode => .viaDecode 0 0
  | .viaInsert u reason => .viaInsert (some u) (u + 1) reason
  | .assumeUnit => .assumeUnit
  | .assumeCode u => .assumeCode (some u)

/-- A proposal need not be trusted. Every slot and label will be compared
against the entire evaluated body, including the requested evidence. -/
private def propose : Body Nat → Except Failure Recipe
  | .identity none .. | .pack none .. | .pack _ _ none .. | .liftMap none ..
  | .quoteU none .. | .quoteU _ none _ | .viaInsert none .. | .assumeCode none => .error .bare
  | .identity _ _ _ .code | .pack _ _ _ _ .code => .error .binder
  | .identity (some u) .. => .ok (.identity u)
  | .pack (some u) .. => .ok (.pack u)
  | .liftMap _ _ _ _ none => .error .missingMap
  | .liftMap (some u) _ _ dir _ => .ok (.liftMap u dir)
  | .quoteU (some u) .. => .ok (.quoteU u)
  | .star => .ok .star
  | .viaDecode .. => .ok .viaDecode
  | .viaInsert (some u) _ reason => .ok (.viaInsert u reason)
  | .assumeUnit => .ok .assumeUnit
  | .assumeCode (some u) => .ok (.assumeCode u)
  | .use _ => .error .stale

def matchBody (b : Body Nat) : Except Failure { r : Recipe // r.written = b } := do
  let r ← propose b
  if h : r.written = b then return ⟨r, h⟩
  else throw .annotation

/-- Public C1 judgment, independent of the replay tree. -/
structure Subject where
  {terms : Nat}
  {level : Nat}
  context : Block 0 terms
  term : Term 0 terms
  type : TypeAt 0 terms level

def Subject.goals (s : Subject) : List Goal :=
  [.valid s.context, .typing s.context s.term s.type]

private abbrev origin : Block 0 0 := .empty .top

private def close (u : Nat) (A : TypeAt 0 1 i) (B : TypeAt 0 2 j) (b : Term 0 2) :
    Subject :=
  let inner : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 1) i j := .mk A B
  let outer : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 0) (u + 1) (max i j) :=
    .mk (.universe u) (.pi inner)
  ⟨origin, .lam outer (.lam inner b), .pi outer⟩

private abbrev frame (u : Nat) := origin.snoc (.universe u)
private abbrev domain (u : Nat) : TypeAt 0 1 u := .el u (.var (Fin.last 0))
private abbrev carrier : Term 0 2 := .var (0 : Fin 2)
private abbrev value : Term 0 2 := .var (Fin.last 1)
private abbrev result (u : Nat) : TypeAt 0 2 u := .el u carrier

private abbrev pair (u : Nat) : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 2) (u + 1) u :=
  .mk (.universe u) (.el u (.var (Fin.last 2)))

/-- A hypothesis stays in the context. A caller cannot get a closed proof by
granting authorization for the hypothesis. -/
def Recipe.subject : Recipe → Subject
  | .identity u => close u (domain u) (result u) value
  | .pack u => close u (domain u) (.sigma (pair u)) (.pair (pair u) carrier value)
  | .liftMap u .up => close u (domain u) (.lift (result u)) (.up (result u) value)
  | .liftMap u .down => close u (.lift (domain u)) (result u) (.down (result u) value)
  | .quoteU u => ⟨origin, .quote (.universe u), .universe (u + 1)⟩
  | .star | .viaDecode | .viaInsert .. => ⟨origin, .star, .unit⟩
  | .assumeUnit => ⟨origin.snoc .unit, .var (Fin.last 0), .unit⟩
  | .assumeCode u => ⟨frame u, .var (Fin.last 0), .universe u⟩

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def valid (u : Nat) : Forest [.valid (frame u)] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def formed (u : Nat) : Forest [.form (frame u) (domain u)] :=
  .cons .elForm (.cons (.lookup (Fin.last 0)) (valid u) .nil) .nil

private def extended {u : Nat} {A : TypeAt 0 1 i} (a : Forest [.form (frame u) A]) :
    Forest [.valid ((frame u).snoc A)] :=
  .cons .snoc (valid u ::ᶠ a) .nil

private def weakened {u : Nat} {A : TypeAt 0 1 i} (a : Forest [.form (frame u) A]) :
    Forest [.form ((frame u).snoc A) (result u)] :=
  .cons .elForm (.cons (.lookup (0 : Fin 2)) (extended a) .nil) .nil

private def closeForest {u : Nat} {A : TypeAt 0 1 i} {B : TypeAt 0 2 j} {b : Term 0 2}
    (a : Forest [.form (frame u) A]) (f : Forest [.form ((frame u).snoc A) B])
    (t : Forest [.typing ((frame u).snoc A) b B]) :
    Forest (close u A B b).goals :=
  let inner : Forest [.form (frame u) (.pi (.mk A B))] := .cons .pi (a ::ᶠ f) .nil
  leaf .empty ::ᶠ .cons .lam
    (.cons .pi (leaf .universeForm ::ᶠ inner) .nil ::ᶠ .cons .lam (inner ::ᶠ t) .nil) .nil

private def packForest (u : Nat) : Forest (Recipe.pack u).subject.goals :=
  let ctx := extended (formed u)
  let fiber : Forest [.valid (((frame u).snoc (domain u)).snoc (.universe u))] :=
    .cons .snoc (ctx ::ᶠ leaf .universeForm) .nil
  let sigma : Forest [.form ((frame u).snoc (domain u)) (.sigma (pair u))] :=
    .cons .sigma (leaf .universeForm ::ᶠ
      .cons .elForm (.cons (.lookup (Fin.last 2)) fiber .nil) .nil) .nil
  closeForest (formed u) sigma
    (.cons .pair (sigma ::ᶠ .cons (.lookup (0 : Fin 2)) ctx .nil ::ᶠ
      .cons (.lookup (Fin.last 1)) ctx .nil) .nil)

private def starProof : Forest [.typing origin .star .unit] :=
  .cons .star (leaf .unit) .nil

private def decodeProof : Forest Recipe.viaDecode.subject.goals :=
  let code : Forest [.typing origin (.quote .unit) (.universe 0)] :=
    .cons .quote (leaf .unit ::ᶠ leaf .universeForm) .nil
  let decoded : Forest [.form origin (.el 0 (.quote .unit))] := .cons .elForm code .nil
  let eq : Forest [.typeEq origin (.el 0 (.quote .unit)) .unit] :=
    .cons .elQuote (decoded ::ᶠ leaf .unit) .nil
  let t : Forest [.typing origin .star (.el 0 (.quote .unit))] :=
    .cons .convert (starProof ::ᶠ .cons .symmType eq .nil ::ᶠ decoded) .nil
  leaf .empty ::ᶠ .cons .convert (t ::ᶠ eq ::ᶠ leaf .unit) .nil

private def quoted (u : Nat) : Forest [.typing origin (.quote (.universe u)) (.universe (u+1))] :=
  .cons .quote (leaf .universeForm ::ᶠ leaf .universeForm) .nil

/-- A change of type by insertion into a constant family. The proof needs
the higher universe even though neither endpoint contains that universe. -/
private def insertionProof (u : Nat) (r : Reason) : Forest (Recipe.viaInsert u r).subject.goals :=
  let c : Term 0 0 := .quote (.universe u)
  let e : Forest [.termEq origin c c (.universe (u + 1))] :=
    match r with
    | .reflexive => .cons .reflTerm (quoted u) .nil
    | .falseGuard => .cons .falseTermEq (quoted u ::ᶠ quoted u ::ᶠ leaf .entails) .nil
  let eq : Forest [.typeEq origin .unit .unit] :=
    .cons (.singleInsertion (A := .universe (u + 1)) (B := .unit) (a := c) (b := c))
      (leaf .universeForm ::ᶠ leaf .unit ::ᶠ e ::ᶠ leaf .unit ::ᶠ leaf .unit) .nil
  leaf .empty ::ᶠ .cons .convert (starProof ::ᶠ eq ::ᶠ leaf .unit) .nil

/-- The ordered forest is determined by the evaluated annotations and
proof fields. An ill-founded side condition still fails during replay. -/
def Recipe.forest : (r : Recipe) → Forest r.subject.goals
  | .identity u =>
    closeForest (formed u) (weakened (formed u)) (.cons (.lookup (Fin.last 1)) (extended (formed u)) .nil)
  | .pack u => packForest u
  | .liftMap u .up =>
    let f : Forest [.form ((frame u).snoc (domain u)) (.lift (result u))] :=
      .cons .liftForm (weakened (formed u)) .nil
    closeForest (formed u) f
      (.cons .up (f ::ᶠ .cons (.lookup (Fin.last 1)) (extended (formed u)) .nil) .nil)
  | .liftMap u .down =>
    let a : Forest [.form (frame u) (.lift (domain u))] := .cons .liftForm (formed u) .nil
    closeForest a (weakened a)
      (.cons .down (weakened a ::ᶠ .cons (.lookup (Fin.last 1)) (extended a) .nil) .nil)
  | .quoteU u => leaf .empty ::ᶠ quoted u
  | .star => leaf .empty ::ᶠ starProof
  | .viaDecode => decodeProof
  | .viaInsert u r => insertionProof u r
  | .assumeUnit =>
    let ctx : Forest [.valid (origin.snoc .unit)] := .cons .snoc (leaf .empty ::ᶠ leaf .unit) .nil
    ctx ::ᶠ .cons (.lookup (Fin.last 0)) ctx .nil
  | .assumeCode u => valid u ::ᶠ .cons (.lookup (Fin.last 0)) (valid u) .nil

def Recipe.report (r : Recipe) : Footprint.Report := Footprint.inspect r.forest

def Recipe.replay (r : Recipe) : Bool := (verifyTyping r.forest).isSome

theorem Recipe.replay_sound {r : Recipe} (ok : r.replay = true) :
    CheckedTyping r.subject.context r.subject.term r.subject.type :=
  verifyTyping_sound (proof := r.forest) ok

end RzkSource.C1.Instance
