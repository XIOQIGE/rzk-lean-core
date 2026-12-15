import RzkCore.C1.Verify

/-!
# Sharpening nullary directed diagram deductions

D §§1–3, Phase III reading edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`,
common specification `8c97f8ab716bc372` (Hub #1675). This fragment has an ordered,
nonempty nullary signature and one directed probe. Its displays are symbol pulls
and plain, patch-free relative sections with a symbol pull as body.
Its deductions are last-coordinate projection, shape pullback retaining the
telescope, and relative evaluation at an admitted tuple.

The D data are defined independently of C1 judgments and share the common shape syntax.
Decoding formation uses the mounted C1 forest verifier. The translated
deductions then use the C1 typed map and typing rules with ambient validity.
Polarity concerns the parameter and conclusion displays in G §1. Every
display in this grammar admits either sign by the symbol and section clauses.
This fragment establishes typing preservation. Equality reflection, reconstruction
and analytic interpretation are separate results.
-/

namespace RzkCore.DiagramCalculus

open C1
open C1.Judgment

/-- The generators are indexed in declaration order; each has empty arity. -/
structure Signature where
  lastPosition : Nat

abbrev Signature.size (S : Signature) : Nat := S.lastPosition + 1
abbrev Signature.Symbol (S : Signature) := Fin S.size

variable {S : Signature} {k l n arity : Nat}

/-- The section label records the exact written domain and body. -/
inductive Display (S : Signature) (k : Nat) where
  | atom (symbol : S.Symbol)
  | relative (arity : Nat) (guard : Tope (k + arity)) (body : S.Symbol)

inductive Sign where
  | positive
  | negative

/-- A symbol pull has both signs. A plain section inherits its body's sign. -/
inductive Polarized {S : Signature} : {k : Nat} → Sign → Display S k → Prop
  | atom {k : Nat} (sign : Sign) (symbol : S.Symbol) : Polarized sign (.atom symbol : Display S k)
  | relative {k arity : Nat} {guard : Tope (k + arity)} :
      Polarized sign (.atom body : Display S (k + arity)) →
      Polarized sign (.relative arity guard body : Display S k)

theorem Display.polarized (A : Display S k) (sign : Sign) : Polarized sign A := by
  cases A with
  | atom symbol => exact .atom sign symbol
  | relative _ _ body => exact .relative (.atom sign body)

def Display.onShapes (A : Display S k) (σ : ShapeTuple l k) : Display S l :=
  match A with
  | .atom symbol => .atom symbol
  | .relative arity guard body => .relative arity (guard.subst (σ.extend arity)) body

inductive Parameters (S : Signature) (k : Nat) : Nat → Type where
  | nil : Parameters S k 0
  | snoc {n : Nat} : Parameters S k n → Display S k → Parameters S k (n + 1)

def Parameters.onShapes (σ : ShapeTuple l k) : {n : Nat} → Parameters S k n → Parameters S l n
  | _, .nil => .nil
  | _, .snoc prior A => .snoc (prior.onShapes σ) (A.onShapes σ)

inductive Parameters.Negative {S : Signature} {k : Nat} : {n : Nat} → Parameters S k n → Prop
  | nil : Negative .nil
  | snoc : Negative prior → Polarized .negative A → Negative (.snoc prior A)

theorem Parameters.negative (params : Parameters S k n) : params.Negative := by
  induction params with
  | nil => exact .nil
  | snoc _ A ih => exact .snoc ih (A.polarized .negative)

structure Probe (S : Signature) (k n : Nat) where
  guard : Tope k
  params : Parameters S k n

def Probe.snoc (X : Probe S k n) (A : Display S k) : Probe S k (n + 1) :=
  ⟨X.guard, X.params.snoc A⟩

/-- Pull back every declared display along the written shape tuple. -/
def Probe.onShapes (X : Probe S k n) (σ : ShapeTuple l k) (guard : Tope l) : Probe S l n :=
  ⟨guard, X.params.onShapes σ⟩

inductive Coordinate (S : Signature) (k : Nat) : Nat → Type where
  | last {n : Nat} : Coordinate S k (n + 1)
  | eval {n : Nat} (arity : Nat) (guard : Tope (k + arity)) (body : S.Symbol)
      (entry : Coordinate S k n) (tuple : ShapeTuple k arity) : Coordinate S k n

def Coordinate.onShapes (σ : ShapeTuple l k) : {n : Nat} → Coordinate S k n → Coordinate S l n
  | _, .last => .last
  | _, .eval arity guard body entry tuple =>
    .eval arity (guard.subst (σ.extend arity)) body (entry.onShapes σ) (σ.comp tuple)

/-- Explicit D proofs with the local guard tests left to the verifier. -/
inductive Proof {S : Signature} :
    {k n : Nat} → (X : Probe S k n) → Coordinate S k n → Display S k → Type where
  | projection {k n : Nat} (X : Probe S k n) (A : Display S k) : Proof (X.snoc A) .last A
  | reindex {k l n : Nat} {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
      (proof : Proof X s A) (σ : ShapeTuple l k) (guard : Tope l) :
      Proof (X.onShapes σ guard) (s.onShapes σ) (A.onShapes σ)
  | evaluate {k n arity : Nat} {X : Probe S k n} {s : Coordinate S k n}
      {guard : Tope (k + arity)} {body : S.Symbol}
      (entry : Proof X s (.relative arity guard body)) (tuple : ShapeTuple k arity) :
      Proof X (.eval arity guard body s tuple) (.atom body)

/-- The code remains at its signature position when ordinary parameters are appended. -/
def Signature.codePosition (S : Signature) (symbol : S.Symbol) (n : Nat) : Fin (S.size + n) :=
  Fin.castLE (Nat.le_add_right S.size n) symbol

/-- A nullary symbol sharpens to the decoding of its own frame position. -/
def Display.sharpen (A : Display S k) (n : Nat) : TypeAt k (S.size + n) 0 :=
  match A with
  | .atom symbol => .el 0 (.var (S.codePosition symbol n))
  | .relative arity guard body =>
    .extension (.mk arity guard (.el 0 (.var (S.codePosition body n))) .nil .plain)

def Coordinate.sharpen : {n : Nat} → Coordinate S k n → Term k (S.size + n)
  | _, .last => .var (Fin.last _)
  | _, .eval arity guard body entry tuple =>
    .eval (.mk arity guard (.el 0 (.var (S.codePosition body _))) .nil .plain) entry.sharpen tuple

private def codeBlock (guard : Tope k) : (count : Nat) → Block k count
  | 0 => .empty guard
  | count + 1 => (codeBlock guard count).snoc (.universe 0)

private theorem codeBlock_onShapes (guard : Tope k) (σ : ShapeTuple l k) (χ : Tope l)
    (count : Nat) : (codeBlock guard count).onShapes σ χ = codeBlock χ count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change ((codeBlock guard count).onShapes σ χ).snoc (.universe 0) =
      (codeBlock χ count).snoc (.universe 0)
    rw [ih]

def Signature.frame (S : Signature) : Block 0 S.size :=
  codeBlock .top S.size

def Signature.weakenedFrame (S : Signature) (guard : Tope k) : Block k S.size :=
  S.frame.onShapes (Fin.elim0 : ShapeTuple k 0) guard

private theorem Signature.frame_weaken (S : Signature) (guard : Tope k) :
    S.weakenedFrame guard = codeBlock guard S.size :=
  codeBlock_onShapes _ _ _ _

def Parameters.sharpen (guard : Tope k) : {n : Nat} → Parameters S k n → Block k (S.size + n)
  | _, .nil => codeBlock guard S.size
  | _, .snoc prior A => (prior.sharpen guard).snoc (A.sharpen _)

def Probe.sharpen (X : Probe S k n) : Block k (S.size + n) :=
  X.params.sharpen X.guard

theorem Probe.sharpen_empty (S : Signature) (guard : Tope k) :
    (⟨guard, .nil⟩ : Probe S k 0).sharpen = S.weakenedFrame guard :=
  (S.frame_weaken guard).symm

private theorem Display.sharpen_onShapes (A : Display S k) (σ : ShapeTuple l k) (n : Nat) :
    (A.onShapes σ).sharpen n = (A.sharpen n).subst (shapeMap σ _) := by
  cases A <;> rfl

private theorem Parameters.sharpen_onShapes (P : Parameters S k n) (φ : Tope k)
    (σ : ShapeTuple l k) (χ : Tope l) :
    (P.onShapes σ).sharpen χ = (P.sharpen φ).onShapes σ χ := by
  induction P with
  | nil => exact (codeBlock_onShapes _ _ _ _).symm
  | snoc prior A ih =>
    change ((prior.onShapes σ).sharpen χ).snoc ((A.onShapes σ).sharpen _) =
      ((prior.sharpen φ).onShapes σ χ).snoc ((A.sharpen _).subst (shapeMap σ _))
    rw [ih, Display.sharpen_onShapes]

theorem Probe.sharpen_onShapes (X : Probe S k n) (σ : ShapeTuple l k) (guard : Tope l) :
    (X.onShapes σ guard).sharpen = X.sharpen.onShapes σ guard :=
  X.params.sharpen_onShapes X.guard σ guard

private theorem Coordinate.sharpen_onShapes (s : Coordinate S k n) (σ : ShapeTuple l k) :
    (s.onShapes σ).sharpen = s.sharpen.subst (shapeMap σ _) := by
  induction s with
  | last => rfl
  | eval arity guard body entry tuple ih =>
    change Tm.eval _ (entry.onShapes σ).sharpen (σ.comp tuple) =
      Tm.eval _ (entry.sharpen.subst (shapeMap σ _)) (σ.comp tuple)
    rw [ih]
    rfl

private theorem codeBlock_lookupPrefix (guard : Tope k) (i : Fin n) :
    (codeBlock guard n).telescope.lookupPrefix i = ⟨1, .universe 0⟩ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Telescope.lookupPrefix_snoc_last _ _
    · change ((codeBlock guard n).telescope.snoc (.universe 0)).lookupPrefix j.castSucc = _
      rw (config := { transparency := .default }) [Telescope.lookupPrefix_snoc_castSucc]
      exact ih j

private theorem Parameters.codeLookupPrefix (P : Parameters S k n) (guard : Tope k)
    (symbol : S.Symbol) :
    (P.sharpen guard).telescope.lookupPrefix (S.codePosition symbol n) = ⟨1, .universe 0⟩ := by
  induction P with
  | nil => exact codeBlock_lookupPrefix _ _
  | @snoc m prior A ih =>
    have index : S.codePosition symbol (m + 1) = (S.codePosition symbol m).castSucc := Fin.ext rfl
    change ((prior.sharpen guard).telescope.snoc (A.sharpen _)).lookupPrefix
      (S.codePosition symbol (m + 1)) = _
    rw (config := { transparency := .default }) [index, Telescope.lookupPrefix_snoc_castSucc]
    exact ih

private theorem codeLookup {Γ : Block k n} {i : Fin n}
    (hp : Γ.telescope.lookupPrefix i = ⟨1, .universe 0⟩) : Γ.lookup i = ⟨1, .universe 0⟩ := by
  unfold Block.lookup Context.lookup
  change (let d := Γ.telescope.lookupPrefix i
          (⟨d.level, d.type.rename _⟩ : Declaration IntervalExpr Tope (root k n))) = _
  rw [hp]
  rfl

open C1.Verify in
private def codeBlockProof (guard : Tope k) :
    (size : Nat) → Forest [.valid (codeBlock guard size)]
  | 0 => .cons .empty .nil .nil
  | size + 1 => .cons .snoc
      (match codeBlockProof guard size with
      | .cons rule children .nil => .cons rule children (.cons .universeForm .nil .nil))
      .nil

/-- Replay the actual level-zero decoding of a chosen variable in the weakened frame. -/
def Signature.verifyDecoding (S : Signature) (guard : Tope k) (symbol : S.Symbol) :
    Option (PLift (CheckedForm (S.weakenedFrame guard) (.el 0 (.var symbol)))) := by
  rw [S.frame_weaken]
  open C1.Verify in
  let frameProof := codeBlockProof guard S.size
  have lookup : (codeBlock guard S.size).lookup symbol = ⟨1, .universe 0⟩ :=
    codeLookup (codeBlock_lookupPrefix _ _)
  have sameGoal := congrArg
    (fun d => Goal.typing (codeBlock guard S.size) (.var symbol) d.type) lookup
  let typed := sameGoal ▸ Forest.cons (.lookup symbol) frameProof .nil
  exact Verify.verifyDecoding
    (match frameProof with
    | .cons rule children .nil => .cons rule children (.cons .elForm typed .nil))

private theorem Display.form (A : Display S k) (P : Parameters S k n) (guard : Tope k)
    (valid : Valid (P.sharpen guard)) : Form (P.sharpen guard) (A.sharpen n) := by
  have atom (symbol : S.Symbol) :
      Form (P.sharpen guard) ((Display.atom symbol : Display S k).sharpen n) := by
    apply Form.el
    have typing := valid.variable (S.codePosition symbol n)
    rw [codeLookup (P.codeLookupPrefix guard symbol)] at typing
    exact typing
  cases A with
  | atom symbol => exact atom symbol
  | relative arity face body =>
    refine .extension ((atom body).weakenShapes face) ?_ ?_ .plain
    · intro _ _ _ atPatch
      cases atPatch
    · intro _ _ _ _ _ _ _ atPatch
      cases atPatch

private theorem Parameters.valid (P : Parameters S k n) (guard : Tope k)
    (frame : Valid (codeBlock guard S.size)) : Valid (P.sharpen guard) := by
  induction P with
  | nil => exact frame
  | snoc _ A ih => exact .snoc ih (A.form _ guard ih)

/-- Check the weakened frame and form the translated telescope in order. -/
def Probe.verify (X : Probe S k n) : Option (PLift (Valid X.sharpen)) := do
  let frame ← S.verifyDecoding X.guard ⟨0, Nat.zero_lt_succ _⟩
  pure ⟨X.params.valid X.guard (S.frame_weaken X.guard ▸ frame.down.valid)⟩

private theorem Probe.lastTyping (X : Probe S k n) (A : Display S k)
    (valid : Valid (X.snoc A).sharpen) :
    CheckedTyping (X.snoc A).sharpen
      (Coordinate.last : Coordinate S k (n + 1)).sharpen (A.sharpen (n + 1)) := by
  have typing := valid.variable (Fin.last (S.size + n))
  change HasType (X.sharpen.snoc (A.sharpen n)) (.var (Fin.last (S.size + n)))
    ((X.sharpen.snoc (A.sharpen n)).lookup _).type at typing
  rw [Block.lookup_last] at typing
  refine ⟨valid, ?_⟩
  cases A with
  | atom => exact typing
  | relative arity guard body =>
    change HasType (X.snoc (.relative arity guard body)).sharpen
      (.var (Fin.last (S.size + n))) (.extension (.mk arity
        (guard.subst ((ShapeTuple.id k).extend arity))
        (.el 0 (.var (S.codePosition body (n + 1)))) .nil .plain)) at typing
    rw (config := { transparency := .default }) [ShapeTuple.extend_id, Tope.subst_id] at typing
    exact typing

@[simp] theorem Probe.sharpen_guard (X : Probe S k n) : X.sharpen.guard = X.guard := by
  obtain ⟨guard, params⟩ := X
  change (params.sharpen guard).guard = guard
  induction params with
  | nil =>
    change (codeBlock guard S.size).guard = guard
    generalize S.size = size
    induction size with
    | zero => rfl
    | succ _ ih => exact ih
  | snoc _ _ ih => exact ih

/-- The translated probe map acts on the actual shapes and preserves all ordinary coordinates. -/
def Probe.shapeSubstitution (_ : Probe S k n) (σ : ShapeTuple l k) :
    RawMap k (S.size + n) l (S.size + n) :=
  shapeMap σ _

theorem Probe.shapeSubstitution_fixesFrame (X : Probe S k n) (σ : ShapeTuple l k)
    (symbol : S.Symbol) :
    (X.shapeSubstitution σ).variables (S.codePosition symbol n) = .var (S.codePosition symbol n) :=
  rfl

private def Probe.verifyShapeMapWithValidity (X : Probe S k n) (σ : ShapeTuple l k)
    (guard : Tope l) (valid : Valid X.sharpen) :
    Option (PLift (TypedMap X.sharpen (X.onShapes σ guard).sharpen (X.shapeSubstitution σ))) :=
  if accepted : guard.checkEntails (X.guard.subst σ) then
    some ⟨by
      rw [Probe.sharpen_onShapes]
      apply TypedMap.onShapes valid
      rw [Probe.sharpen_guard]
      exact (Tope.checkEntails_eq_true_iff _ _).mp accepted⟩
  else
    none

/-- Check the probe and the local guard premise for its actual shape pullback. -/
def Probe.verifyShapeMap (X : Probe S k n) (σ : ShapeTuple l k) (guard : Tope l) :
    Option (PLift (TypedMap X.sharpen (X.onShapes σ guard).sharpen (X.shapeSubstitution σ))) := do
  let valid ← X.verify
  X.verifyShapeMapWithValidity σ guard valid.down

private theorem reindexProbe {X : Probe S k n} {s : Coordinate S k n}
    {A : Display S k} (h : CheckedTyping X.sharpen s.sharpen (A.sharpen n))
    {σ : ShapeTuple l k} {guard : Tope l}
    (map : TypedMap X.sharpen (X.onShapes σ guard).sharpen (X.shapeSubstitution σ)) :
    CheckedTyping (X.onShapes σ guard).sharpen (s.onShapes σ).sharpen ((A.onShapes σ).sharpen n) := by
  rw [Display.sharpen_onShapes, Coordinate.sharpen_onShapes]
  exact h.subst map

private theorem evaluateProbe {X : Probe S k n} {s : Coordinate S k n}
    {guard : Tope (k + arity)} {body : S.Symbol} {tuple : ShapeTuple k arity}
    (h : CheckedTyping X.sharpen s.sharpen ((Display.relative arity guard body).sharpen n))
    (admitted : X.guard.Entails (guard.subst tuple.insert)) :
    CheckedTyping X.sharpen (Coordinate.eval arity guard body s tuple).sharpen
      ((Display.atom body : Display S k).sharpen n) :=
  ⟨h.valid, h.derives.evaluate h.valid (by simpa using admitted)⟩

/-- Check each written D deduction and return the exact translated typing. -/
def Proof.verify :
    {k n : Nat} → {X : Probe S k n} → {s : Coordinate S k n} → {A : Display S k} →
    Proof X s A → Option (PLift (CheckedTyping X.sharpen s.sharpen (A.sharpen n)))
  | _, _, _, _, _, .projection X A => do
    let valid ← (X.snoc A).verify
    pure ⟨X.lastTyping A valid.down⟩
  | _, _, _, _, _, .reindex (X := X) proof σ guard => do
    let computed ← proof.verify
    let map ← X.verifyShapeMapWithValidity σ guard computed.down.valid
    pure ⟨reindexProbe computed.down map.down⟩
  | _, _, _, _, _, .evaluate (X := X) (guard := guard) entry tuple => do
    let computed ← entry.verify
    if accepted : X.guard.checkEntails (guard.subst tuple.insert) then
      pure ⟨evaluateProbe computed.down ((Tope.checkEntails_eq_true_iff _ _).mp accepted)⟩
    else
      none

/-- A successful check yields the translated term at the exact translated display
in a valid C1 context, and the negative parameters and positive conclusion of G §1. -/
theorem Proof.sharpen_sound {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    {proof : Proof X s A} (accepted : proof.verify.isSome = true) :
    X.params.Negative ∧ Polarized .positive A ∧ CheckedTyping X.sharpen s.sharpen (A.sharpen n) :=
  ⟨X.params.negative, A.polarized .positive, (proof.verify.get accepted).down⟩

end RzkCore.DiagramCalculus
