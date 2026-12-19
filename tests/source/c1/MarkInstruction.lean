import RzkSource.C1.MarkInstruction

namespace RzkSource.C1.MarkInstruction.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

#print axioms Generates.safe
#print axioms Follows.intro
#print axioms check_sound

private def leaf (rule : Rule [] g) : Forest [g] := .cons rule .nil .nil

private def prepend : Forest [g] → Forest gs → Forest (g :: gs)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def line (Γ : Block k n) (r : IntervalExpr k) : Forest [.typing Γ (.line r) .marked] :=
  .cons .line (leaf .marked) .nil

private def equal (Γ : Block k n) (r s : IntervalExpr k) :
    Forest [.termEq Γ (.line r) (.line s) .marked] :=
  .cons .lineEq (line Γ r ::ᶠ line Γ s ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil

private def result {Γ : Block k n} {p : Problem k n l} {i : Instruction k n}
    (data : Inputs Γ p i) : Option Failure :=
  match check data with
  | .ok _ => none
  | .error failure => some failure

private abbrev X : Block 0 0 := .empty .top
private abbrev Y := X.domain 1 .top
private abbrev x : IntervalExpr 1 := .coord 0
private abbrev face : Tope 1 := .le x .zero
private abbrev idObs : Term 1 1 := .var (0 : Fin 1)

private abbrev lineProblem (ψ : Tope 1) (tag : Postfix 1 0) (r : IntervalExpr 1) :
    Problem 0 0 0 :=
  ⟨ψ, .marked, .cons face (.line .zero) .nil, tag, .line r⟩

private def onLine (ψ : Tope 1) (tag : Postfix 1 0) (r : IntervalExpr 1)
    (i : Instruction 0 0) (observer : Forest (tag.goals (X.domain 1 ψ) .marked))
    (guard : Forest (Instruction.goals X ψ (.line r) tag.expand i)) :
    Inputs X (lineProblem ψ tag r) i :=
  let patch := (X.domain 1 ψ).restrict face
  ⟨leaf .empty, leaf .marked, .cons .typesCons (line patch .zero ::ᶠ leaf .typesNil) .nil,
    .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil, observer,
    line (X.domain 1 ψ) r,
    .cons .agreementsCons (equal patch r .zero ::ᶠ leaf .agreementsNil) .nil, guard⟩

private def byLine (ψ : Tope 1) (g r : IntervalExpr 1) :=
  onLine ψ (.moving none) r (.safe (.line g)) .nil
    (line (X.domain 1 ψ) r ::ᶠ equal (X.domain 1 ψ) g r)

#guard result (onLine .top .plain x .omitted .nil .nil) == none
#guard result (onLine .top .plain x (.safe (.line x)) .nil .nil) == some .unexpectedInstruction
#guard result (onLine .top (.moving none) x .omitted .nil .nil) == some .missingInstruction
#guard result (byLine .top x x) == none
#guard result (onLine .top (.fixed none) x (.safe (.line x)) .nil
    (line Y x ::ᶠ equal Y x x)) == none

-- Equality at the patch cannot license safety everywhere. Restricting the
-- actual domain instead makes the very same transfer valid.
#guard result (byLine .top .zero x) == some .invalidTransfer
#guard result (byLine face .zero x) == none
-- A valid line generator does not discharge boundary agreement.
#guard result (byLine .top .one .one) == some .invalidAbstraction

private abbrev unitProblem : Problem 0 0 0 :=
  ⟨.top, .unit, .nil, .fixed none, .star⟩

private def missingD : Inputs X unitProblem .omitted :=
  ⟨leaf .empty, leaf .unit, leaf .typesNil, leaf .overlapsNil, .nil,
    .cons .star (leaf .unit) .nil, leaf .agreementsNil, .nil⟩

#guard result missingD == some .identityNeedsLiteralD

-- An explicit observer at D still works on the unit fiber.
private def unitObs : Inputs X
    (⟨.top, .unit, .nil, .fixed (some (.line .zero)), .star⟩ : Problem 0 0 0)
    (.base (.line .zero)) :=
  ⟨leaf .empty, leaf .unit, leaf .typesNil, leaf .overlapsNil,
    line (Y.snoc (.unit : TypeAt 1 0 0)) .zero, .cons .star (leaf .unit) .nil,
    leaf .agreementsNil, line X .zero ::ᶠ equal Y .zero .zero⟩

#guard result unitObs == none

private abbrev Z := X.snoc (.marked : TypeAt 0 0 0)
private abbrev z : Term 0 1 := .var (0 : Fin 1)
private abbrev weakened : Term 1 1 := .var (0 : Fin 1)

private def validZ : Forest [.valid Z] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .marked) .nil

private def fixedZ (ψ : Tope 1) : Inputs Z
    (⟨ψ, .marked, .nil, .fixed none, weakened⟩ : Problem 0 1 0) (.base z) :=
  let ambient : Forest [.typing Z z .marked] := .cons (.lookup 0) validZ .nil
  let typed : Forest [.typing (Z.domain 1 ψ) weakened .marked] :=
    .cons (.lookup 0) (.cons (.domain (Γ := Z) (arity := 1) (ψ := ψ)) validZ .nil) .nil
  ⟨validZ, leaf .marked, leaf .typesNil, leaf .overlapsNil, .nil, typed, leaf .agreementsNil,
    ambient ::ᶠ .cons .reflTerm typed .nil⟩

-- A supplied witness uses no chosen section, even on an empty domain.
#guard result (fixedZ .top) == none
#guard result (fixedZ .bot) == none
#guard result (onLine .top (.fixed none) .zero (.base (.line .zero)) .nil
    (line X .zero ::ᶠ equal Y .zero .zero)) == none
#guard result (onLine .top (.moving none) .zero (.base (.line .zero)) .nil .nil) ==
    some .baseRequiresFixed
#guard result (onLine .top (.fixed none) x (.base (.line .zero)) .nil
    (line X .zero ::ᶠ equal Y x .zero)) == some .invalidBase

-- An explicit second projection observes a pair in the extended telescope.
-- Its actual beta equation is oriented from the observation to weakened d.
private abbrev prod (n : Nat) : Binder IntervalExpr Tope (root 1 n) 0 0 :=
  .mk .unit .marked
private abbrev sndObs : Term 1 1 := .snd (prod 1) idObs
private abbrev pair : Term 1 0 := .pair (prod 0) .star (.line .zero)

private def formedProd : Forest [.form Y (.sigma (prod 0))] :=
  .cons .sigma (leaf .unit ::ᶠ leaf .marked) .nil

private def validY : Forest [.valid Y] :=
  .cons (.domain (Γ := X) (arity := 1) (ψ := .top)) (leaf .empty) .nil

private def second : Inputs X
    (⟨.top, .sigma (prod 0), .nil, .fixed (some sndObs), pair⟩ : Problem 0 0 0)
    (.base (.line .zero)) :=
  let valid : Forest [.valid (Y.snoc (.sigma (prod 0)))] :=
    .cons .snoc (validY ::ᶠ formedProd) .nil
  let obs : Forest [.typing (Y.snoc (.sigma (prod 0))) sndObs .marked] :=
    .cons .snd (valid ::ᶠ .cons (.lookup 0) valid .nil) .nil
  let unit : Forest [.typing Y .star .unit] := .cons .star (leaf .unit) .nil
  let fields := formedProd ::ᶠ unit ::ᶠ line Y .zero
  ⟨leaf .empty, formedProd, leaf .typesNil, leaf .overlapsNil, obs,
    .cons .pair fields .nil, leaf .agreementsNil,
    line X .zero ::ᶠ .cons .sndBeta (validY ::ᶠ fields) .nil⟩

#guard result second == none

-- A genuine evaluation in Y. The observed term is the evaluation itself,
-- with the tuple inserted into the freshly bound second coordinate.
private abbrev j : IntervalExpr 2 := .coord 1
private abbrev inner : Label 1 0 1 0 := .mk 1 .top .marked .nil (.moving (.var (0 : Fin 1)))
private abbrev sect : Term 1 0 := .abs inner (.line j)
private abbrev point : ShapeTuple 1 1 := fun _ => x
private abbrev ev : Term 1 0 := .eval inner sect point
private abbrev W := Y.domain 1 .top

private def innerForm : Forest [.form Y (.extension inner)] :=
  let valid : Forest [.valid W] :=
    .cons (.domain (Γ := Y) (arity := 1) (ψ := .top)) validY .nil
  let obs : Forest [.typing (W.snoc (.marked : TypeAt 2 0 0)) (.var (0 : Fin 1)) .marked] :=
    .cons (.lookup 0) (.cons .snoc (valid ::ᶠ leaf .marked) .nil) .nil
  .cons .extension (leaf .marked ::ᶠ leaf .typesNil ::ᶠ leaf .overlapsNil ::ᶠ
    .cons .moving (leaf .marked ::ᶠ obs) .nil) .nil

private def innerSect : Forest [.typing Y sect (.extension inner)] :=
  .cons .abs (innerForm ::ᶠ line W j ::ᶠ leaf .agreementsNil ::ᶠ
    .cons .introMoving (.cons .safeLine (line W j) .nil) .nil) .nil

private def evTyped : Forest [.typing Y ev .marked] :=
  .cons .eval (innerForm ::ᶠ innerSect ::ᶠ leaf .entails ::ᶠ leaf .marked) .nil

private def movingEval : Inputs X
    (⟨.top, .marked, .nil, .moving none, ev⟩ : Problem 0 0 0)
    (.safe (.moving inner sect point)) :=
  ⟨leaf .empty, leaf .marked, leaf .typesNil, leaf .overlapsNil, .nil, evTyped,
    leaf .agreementsNil, innerForm ::ᶠ innerSect ::ᶠ leaf .marked ::ᶠ evTyped ::ᶠ evTyped ::ᶠ
      .cons .reflTerm evTyped .nil⟩

#guard result movingEval == none

-- Changing the tag on the *eliminated* extension cannot yield moving safety.
private abbrev other (t : Mark 2 0) : Label 1 0 1 0 := .mk 1 .top .marked .nil t

private abbrev fixedInner := other (.fixed (.var (0 : Fin 1)))

#guard result (onLine .top (.moving none) x
    (.safe (.moving fixedInner (.abs fixedInner (.line j)) point)) .nil .nil) ==
    some .fixedElimination
#guard result (onLine .top (.moving none) x
    (.safe (.moving (other .plain) (.abs (other .plain) (.line j)) point)) .nil .nil) ==
    some .plainElimination

-- Even a constant observer does not make an inadmissible tuple, invalid
-- section or unrelated observation into an acceptable moving generator.
private abbrev onlyZero : Tope 2 := .le j .zero
private abbrev restricted : Label 1 0 1 0 :=
  .mk 1 onlyZero .marked .nil (.moving (.line .one))
private abbrev restrictedSect : Term 1 0 := .abs restricted (.line .one)
private abbrev R := Y.domain 1 onlyZero

private def restrictedForm : Forest [.form Y (.extension restricted)] :=
  .cons .extension (leaf .marked ::ᶠ leaf .typesNil ::ᶠ leaf .overlapsNil ::ᶠ
    .cons .moving (leaf .marked ::ᶠ line (R.snoc (.marked : TypeAt 2 0 0)) .one) .nil) .nil

private def restrictedProof (g : IntervalExpr 2) :
    Forest [.typing Y restrictedSect (.extension restricted)] :=
  .cons .abs (restrictedForm ::ᶠ line R .one ::ᶠ leaf .agreementsNil ::ᶠ
    .cons .introMoving (.cons .safeEq (line R .one ::ᶠ
      .cons .safeLine (line R g) .nil ::ᶠ equal R g .one) .nil) .nil) .nil

private def constant (r : IntervalExpr 1) (g : IntervalExpr 2) (u : IntervalExpr 1) : Inputs X
    (⟨.top, .marked, .nil, .moving none, .line u⟩ : Problem 0 0 0)
    (.safe (.moving restricted restrictedSect (fun _ => r))) :=
  ⟨leaf .empty, leaf .marked, leaf .typesNil, leaf .overlapsNil, .nil, line Y u,
    leaf .agreementsNil, restrictedForm ::ᶠ restrictedProof g ::ᶠ leaf .marked ::ᶠ
      line Y .one ::ᶠ line Y u ::ᶠ equal Y .one u⟩

#guard result (constant .zero .one .one) == none
#guard result (constant .one .one .one) == some .outsideDomain
#guard result (constant .zero .zero .one) == some .invalidGenerator
#guard result (constant .zero .one .zero) == some .invalidTransfer

-- Consume the public theorem on an actual result, including its written choice.
example : MarkIntro (arity := 1) X .top (.moving idObs) (.line x) := by
  have ok : (check (byLine .top x x)).toOption.isSome = true := by rfl
  generalize h : check (byLine .top x x) = trial at ok
  cases trial with
  | error _ => contradiction
  | ok out => exact (check_sound _ out h).2.2.intro .empty

end RzkSource.C1.MarkInstruction.Tests
