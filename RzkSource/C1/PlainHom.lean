import RzkCore.C1.Verify

/-!
# Plain directed homs for C1 certificates

One fresh coordinate, the full interval and two ordered faces. Each endpoint
is the weakening of a term in the original block. This is the plain hom of
Examples 0.1. An ordinary argument is separate from the shape coordinate.
-/

namespace RzkSource.C1.PlainHom

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

abbrev zeroFace (k : Nat) : Tope (k + 1) := .le (.coord (Fin.last k)) .zero
abbrev oneFace (k : Nat) : Tope (k + 1) := .le .one (.coord (Fin.last k))

abbrev fiber (A : TypeAt k n level) : TypeAt (k + 1) n level :=
  A.subst (Substitution.weakenShapes (root k n) 1)

abbrev point (x : Term k n) : Term (k + 1) n :=
  x.subst (Substitution.weakenShapes (root k n) 1)

/-- The first patch is the source and the second patch is the target. -/
def label (A : TypeAt k n level) (x y : Term k n) : Label k n 1 level :=
  .mk 1 .top (fiber A) (.cons (zeroFace k) (point x)
    (.cons (oneFace k) (point y) .nil)) .plain

variable {Γ : Block k n} {A : TypeAt k n level} {x y : Term k n}

abbrev domain (Γ : Block k n) := Γ.domain 1 .top
abbrev start (Γ : Block k n) := (domain Γ).restrict (zeroFace k)
abbrev finish (Γ : Block k n) := (domain Γ).restrict (oneFace k)
abbrev overlap (Γ : Block k n) := (start Γ).restrict (oneFace k)

/-- Build a leaf. Any local check remains a verifier obligation. -/
def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

def validDomain (h : Forest [.valid Γ]) : Forest [.valid (domain Γ)] :=
  .cons .domain h .nil

def validStart (h : Forest [.valid Γ]) : Forest [.valid (start Γ)] :=
  .cons .restrict (validDomain h) .nil

def validFinish (h : Forest [.valid Γ]) : Forest [.valid (finish Γ)] :=
  .cons .restrict (validDomain h) .nil

def validOverlap (h : Forest [.valid Γ]) : Forest [.valid (overlap Γ)] :=
  .cons .restrict (validStart h) .nil

/-- Form the ordered plain hom. The two overlap typings are required even
on the contradictory intersection. The verifier checks the falsity premise. -/
def form (hf : Forest [.form (domain Γ) (fiber A)])
    (hx : Forest [.typing (start Γ) (point x) (fiber A)])
    (hy : Forest [.typing (finish Γ) (point y) (fiber A)])
    (hx' : Forest [.typing (overlap Γ) (point x) (fiber A)])
    (hy' : Forest [.typing (overlap Γ) (point y) (fiber A)]) :
    Forest [.form Γ (.extension (label A x y))] :=
  let both : Forest [.termEq (overlap Γ) (point x) (point y) (fiber A)] :=
    .cons .falseTermEq (hx' ::ᶠ hy' ::ᶠ leaf .entails) .nil
  .cons .extension
    (hf ::ᶠ .cons .typesCons (hx ::ᶠ .cons .typesCons (hy ::ᶠ leaf .typesNil) .nil) .nil ::ᶠ
      .cons .overlapsCons (.cons .rowCons (both ::ᶠ leaf .rowNil) .nil ::ᶠ
        .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil ::ᶠ
      leaf .plain) .nil

/-- Abstract a body checked on the whole interval and agreeing on the two faces. -/
def intro {t : Term (k + 1) n}
    (hf : Forest [.form Γ (.extension (label A x y))])
    (ht : Forest [.typing (domain Γ) t (fiber A)])
    (hl : Forest [.termEq (start Γ) t (point x) (fiber A)])
    (hr : Forest [.termEq (finish Γ) t (point y) (fiber A)]) :
    Forest [.typing Γ (.abs (label A x y) t) (.extension (label A x y))] :=
  .cons .abs (hf ::ᶠ ht ::ᶠ
    .cons .agreementsCons (hl ::ᶠ .cons .agreementsCons (hr ::ᶠ leaf .agreementsNil) .nil) .nil ::ᶠ
    leaf .introPlain) .nil

/-- Select the source. A supplied occurrence and the image face are both checked. -/
def fromStart {s : Term k n} (r : ShapeTuple k 1) (requested : Nat)
    (h : Forest [.valid Γ]) (hs : Forest [.typing Γ s (.extension (label A x y))]) :
    Forest [.termEq Γ (.eval (label A x y) s r)
      (instanceTerm (point x) r) (instanceType (fiber A) r)] :=
  let req : Forest [.forcedInstance Γ (label A x y) s r requested
      (instanceTerm (point x) r) (instanceType (fiber A) r)] :=
    .cons (.forceInstance (face := zeroFace k) (value := point x) 0)
      (h ::ᶠ hs ::ᶠ leaf .entails ::ᶠ leaf .patchFirst ::ᶠ leaf .entails ::ᶠ leaf .index) .nil
  .cons .instanceEquation req .nil

/-- Select the target, retaining the step past the first occurrence. -/
def fromFinish {s : Term k n} (r : ShapeTuple k 1) (requested : Nat)
    (h : Forest [.valid Γ]) (hs : Forest [.typing Γ s (.extension (label A x y))]) :
    Forest [.termEq Γ (.eval (label A x y) s r)
      (instanceTerm (point y) r) (instanceType (fiber A) r)] :=
  let req : Forest [.forcedInstance Γ (label A x y) s r requested
      (instanceTerm (point y) r) (instanceType (fiber A) r)] :=
    .cons (.forceInstance (face := oneFace k) (value := point y) 1)
      (h ::ᶠ hs ::ᶠ leaf .entails ::ᶠ .cons .patchNext (leaf .patchFirst) .nil ::ᶠ
        leaf .entails ::ᶠ leaf .index) .nil
  .cons .instanceEquation req .nil

end RzkSource.C1.PlainHom
