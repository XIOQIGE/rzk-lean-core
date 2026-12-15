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
The translated deductions generate C1 forests with ambient validity, decoding
formation, variable lookup and evaluation. Shape reindexing acts on the written
deduction before generating the forest in the pulled-back probe.
Polarity concerns the parameter and conclusion displays in G §1. Every
display in this grammar admits either sign by the symbol and section clauses.
This fragment establishes typing preservation. Equality reflection, reconstruction
and analytic interpretation are separate results.
-/

namespace RzkCore.DiagramCalculus

open C1
open C1.Judgment
open C1.Verify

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

theorem Display.sharpen_onShapes (A : Display S k) (σ : ShapeTuple l k) (n : Nat) :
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

theorem Coordinate.sharpen_onShapes (s : Coordinate S k n) (σ : ShapeTuple l k) :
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

private def prepend {goal : Goal} (head : Decorated [goal]) (tail : Decorated goals) :
    Decorated (goal :: goals) :=
  match head with
  | .cons rule side children .nil => .cons rule side children tail

private def codeBlockCertificate (guard : Tope k) :
    (size : Nat) → Decorated [.valid (codeBlock guard size)]
  | 0 => .cons .empty trivial .nil .nil
  | size + 1 => .cons .snoc trivial
      (prepend (codeBlockCertificate guard size) (.cons .universeForm trivial .nil .nil)) .nil

private def codeDecodingCertificate {Γ : Block k n} {i : Fin n}
    (lookup : Γ.lookup i = ⟨1, .universe 0⟩) (ambient : Decorated [.valid Γ]) :
    Decorated [.form Γ (.el 0 (.var i))] :=
  let sameGoal := congrArg (fun d => Goal.typing Γ (.var i) d.type) lookup
  .cons .elForm trivial (sameGoal ▸ Decorated.cons (.lookup i) trivial ambient .nil) .nil

private def Signature.decodingCertificate (S : Signature) (guard : Tope k) (symbol : S.Symbol) :
    Decorated [.valid (S.weakenedFrame guard), .form (S.weakenedFrame guard) (.el 0 (.var symbol))] := by
  rw [S.frame_weaken]
  let ambient := codeBlockCertificate guard S.size
  exact prepend ambient
    (codeDecodingCertificate (codeLookup (codeBlock_lookupPrefix guard symbol)) ambient)

/-- Replay the actual level-zero decoding of a chosen variable in the weakened frame. -/
def Signature.verifyDecoding (S : Signature) (guard : Tope k) (symbol : S.Symbol) :
    Option (PLift (CheckedForm (S.weakenedFrame guard) (.el 0 (.var symbol)))) :=
  Verify.verifyDecoding (S.decodingCertificate guard symbol).erase

theorem Signature.verifyDecoding_complete (S : Signature) (guard : Tope k) (symbol : S.Symbol) :
    (S.verifyDecoding guard symbol).isSome = true :=
  Verify.verifyDecoding_complete (S.decodingCertificate guard symbol)

private def Probe.atomCertificate (X : Probe S k n) (symbol : S.Symbol)
    (ambient : Decorated [.valid X.sharpen]) :
    Decorated [.form X.sharpen ((Display.atom symbol : Display S k).sharpen n)] :=
  codeDecodingCertificate (codeLookup (X.params.codeLookupPrefix X.guard symbol)) ambient

private def Display.formCertificate (A : Display S k) (X : Probe S k n)
    (ambient : Decorated [.valid X.sharpen]) : Decorated [.form X.sharpen (A.sharpen n)] := by
  cases A with
  | atom symbol => exact X.atomCertificate symbol ambient
  | relative arity face body =>
    let σ := ShapeTuple.weaken k arity
    let χ := (X.guard.subst σ).and face
    let domain := X.onShapes σ χ
    have scope : domain.sharpen = X.sharpen.domain arity face := by
      rw [Probe.sharpen_onShapes]
      simp only [Block.domain, Probe.sharpen_guard]
      rfl
    let domainAmbient : Decorated [.valid domain.sharpen] :=
      scope.symm ▸ Decorated.cons .domain trivial ambient .nil
    let bodyForm := domain.atomCertificate body domainAmbient
    rw [scope] at bodyForm
    exact .cons .extension trivial
      (prepend bodyForm (.cons .typesNil trivial .nil
        (.cons .overlapsNil trivial .nil (.cons .plain trivial .nil .nil)))) .nil

private def Parameters.validCertificate (guard : Tope k) :
    {n : Nat} → (params : Parameters S k n) → Decorated [.valid (params.sharpen guard)]
  | _, .nil => codeBlockCertificate guard S.size
  | _, .snoc prior A =>
    let ambient := prior.validCertificate guard
    .cons .snoc trivial (prepend ambient (A.formCertificate ⟨guard, prior⟩ ambient)) .nil

private def Probe.validCertificate (X : Probe S k n) : Decorated [.valid X.sharpen] :=
  X.params.validCertificate X.guard

private theorem Probe.lastLookup (X : Probe S k n) (A : Display S k) :
    (X.snoc A).sharpen.lookup (Fin.last (S.size + n)) = ⟨0, A.sharpen (n + 1)⟩ := by
  change (X.sharpen.snoc (A.sharpen n)).lookup (Fin.last (S.size + n)) = _
  rw [Block.lookup_last]
  cases A with
  | atom => rfl
  | relative arity guard body =>
    change (⟨0, .extension (.mk arity (guard.subst ((ShapeTuple.id k).extend arity))
      (.el 0 (.var (S.codePosition body (n + 1)))) .nil .plain)⟩ :
        Declaration IntervalExpr Tope (root k (S.size + (n + 1)))) = _
    rw (config := { transparency := .default }) [ShapeTuple.extend_id, Tope.subst_id]
    rfl

private def Probe.lastCertificate (X : Probe S k n) (A : Display S k) :
    Decorated [.typing (X.snoc A).sharpen
      (Coordinate.last : Coordinate S k (n + 1)).sharpen (A.sharpen (n + 1))] :=
  let sameGoal := congrArg
    (fun d => Goal.typing (X.snoc A).sharpen (.var (Fin.last (S.size + n))) d.type) (X.lastLookup A)
  sameGoal ▸ Decorated.cons (.lookup _) trivial (X.snoc A).validCertificate .nil

private theorem codeBlock_valid (guard : Tope k) (count : Nat) :
    Valid (codeBlock guard count) := by
  induction count with
  | zero => exact .empty
  | succ count valid => exact .snoc valid .universe

/-- Check the translated telescope in declaration order. An empty parameter
telescope only forms the frame, whose declarations are all universes. -/
def Probe.verify : {n : Nat} → (X : Probe S k n) → Option (PLift (Valid X.sharpen))
  | _, ⟨guard, .nil⟩ => some ⟨codeBlock_valid guard S.size⟩
  | _, ⟨guard, .snoc prior A⟩ =>
    let priorProbe : Probe S k _ := ⟨guard, prior⟩
    (Verify.verifyTyping
      (prepend (priorProbe.snoc A).validCertificate (priorProbe.lastCertificate A)).erase).map
      (fun checked => ⟨checked.down.valid⟩)

/-- The translated probe map acts on the actual shapes and preserves all ordinary coordinates. -/
def Probe.shapeSubstitution (_ : Probe S k n) (σ : ShapeTuple l k) :
    RawMap k (S.size + n) l (S.size + n) :=
  shapeMap σ _

theorem Probe.shapeSubstitution_fixesFrame (X : Probe S k n) (σ : ShapeTuple l k)
    (symbol : S.Symbol) :
    (X.shapeSubstitution σ).variables (S.codePosition symbol n) = .var (S.codePosition symbol n) :=
  rfl

private theorem Probe.typedShapeMap (X : Probe S k n) (σ : ShapeTuple l k)
    (guard : Tope l) (valid : Valid X.sharpen) (entails : guard.Entails (X.guard.subst σ)) :
    TypedMap X.sharpen (X.onShapes σ guard).sharpen (X.shapeSubstitution σ) := by
  rw [Probe.sharpen_onShapes]
  apply TypedMap.onShapes valid
  rwa [Probe.sharpen_guard]

/-- Check the probe and the local guard premise for its actual shape pullback. -/
def Probe.verifyShapeMap (X : Probe S k n) (σ : ShapeTuple l k) (guard : Tope l) :
    Option (PLift (TypedMap X.sharpen (X.onShapes σ guard).sharpen (X.shapeSubstitution σ))) := do
  let valid ← X.verify
  if accepted : guard.checkEntails (X.guard.subst σ) then
    pure ⟨X.typedShapeMap σ guard valid.down ((Tope.checkEntails_eq_true_iff _ _).mp accepted)⟩
  else
    none

/-- Every written reindexing and evaluation satisfies its own guard premise. -/
def Proof.Admitted :
    {k n : Nat} → {X : Probe S k n} → {s : Coordinate S k n} → {A : Display S k} →
    Proof X s A → Prop
  | _, _, _, _, _, .projection _ _ => True
  | _, _, _, _, _, .reindex (X := X) proof σ guard =>
    proof.Admitted ∧ guard.Entails (X.guard.subst σ)
  | _, _, _, _, _, .evaluate (X := X) (guard := guard) entry tuple =>
    entry.Admitted ∧ X.guard.Entails (guard.subst tuple.insert)

private def decideEntails (φ ψ : Tope k) : Decidable (φ.Entails ψ) :=
  decidable_of_iff (φ.checkEntails ψ = true) (Tope.checkEntails_eq_true_iff φ ψ)

instance Proof.decideAdmitted :
    {k n : Nat} → {X : Probe S k n} → {s : Coordinate S k n} → {A : Display S k} →
    (proof : Proof X s A) → Decidable proof.Admitted
  | _, _, _, _, _, .projection _ _ => isTrue trivial
  | _, _, _, _, _, .reindex (X := X) proof σ guard =>
    @instDecidableAnd _ _ (decideAdmitted proof) (decideEntails guard (X.guard.subst σ))
  | _, _, _, _, _, .evaluate (X := X) (guard := guard) entry tuple =>
    @instDecidableAnd _ _ (decideAdmitted entry) (decideEntails X.guard (guard.subst tuple.insert))

/-- Reindexing is eliminated by acting on the written labels, tuples and probes,
while preserving the local admission proofs. -/
private inductive LocalProof {S : Signature} :
    {k n : Nat} → (X : Probe S k n) → Coordinate S k n → Display S k → Type where
  | projection {k n : Nat} (X : Probe S k n) (A : Display S k) : LocalProof (X.snoc A) .last A
  | evaluate {k n arity : Nat} {X : Probe S k n} {s : Coordinate S k n}
      {guard : Tope (k + arity)} {body : S.Symbol}
      (entry : LocalProof X s (.relative arity guard body)) (tuple : ShapeTuple k arity)
      (admitted : X.guard.Entails (guard.subst tuple.insert)) :
      LocalProof X (.eval arity guard body s tuple) (.atom body)

private def LocalProof.onShapes (σ : ShapeTuple l k) (χ : Tope l) :
    {n : Nat} → {X : Probe S k n} → {s : Coordinate S k n} → {A : Display S k} →
    LocalProof X s A → χ.Entails (X.guard.subst σ) →
    LocalProof (X.onShapes σ χ) (s.onShapes σ) (A.onShapes σ)
  | _, _, _, _, .projection X A, _ => .projection (X.onShapes σ χ) (A.onShapes σ)
  | _, _, _, _, .evaluate (guard := guard) entry tuple guardAdmitted, admitted =>
    .evaluate (onShapes σ χ entry admitted) (σ.comp tuple) (by
      change χ.Entails ((guard.subst (σ.extend _)).subst (σ.comp tuple).insert)
      rw [← Tope.subst_comp, ← ShapeTuple.insert_square, Tope.subst_comp]
      intro d chain holds
      exact (guardAdmitted.subst σ) d chain (admitted d chain holds))

private def Proof.localize :
    {k n : Nat} → {X : Probe S k n} → {s : Coordinate S k n} → {A : Display S k} →
    (proof : Proof X s A) → proof.Admitted → LocalProof X s A
  | _, _, _, _, _, .projection X A, _ => .projection X A
  | _, _, _, _, _, .reindex proof σ guard, admitted =>
    LocalProof.onShapes σ guard (proof.localize admitted.1) admitted.2
  | _, _, _, _, _, .evaluate entry tuple, admitted =>
    .evaluate (entry.localize admitted.1) tuple admitted.2

private def LocalProof.typingCertificate :
    {n : Nat} → {X : Probe S k n} → {s : Coordinate S k n} → {A : Display S k} →
    LocalProof X s A → Decorated [.typing X.sharpen s.sharpen (A.sharpen n)]
  | _, _, _, _, .projection X A => X.lastCertificate A
  | _, X, _, _, .evaluate (arity := arity) (guard := guard) (body := body) entry tuple admitted =>
    have test : X.sharpen.guard.Entails (guard.subst tuple.insert) := by
      rwa [Probe.sharpen_guard]
    .cons .eval trivial
      (prepend ((Display.relative arity guard body).formCertificate X X.validCertificate)
        (prepend (typingCertificate entry)
          (.cons .entails test .nil (X.atomCertificate body X.validCertificate)))) .nil

private def Proof.certificate {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    (proof : Proof X s A) (admitted : proof.Admitted) :
    Decorated [.valid X.sharpen, .typing X.sharpen s.sharpen (A.sharpen n)] :=
  prepend X.validCertificate (proof.localize admitted).typingCertificate

/-- Generate the C1 validity and typing roots for the exact sharpened deduction. -/
def Proof.sharpenForest {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    (proof : Proof X s A) : Option (Forest [.valid X.sharpen, .typing X.sharpen s.sharpen (A.sharpen n)]) :=
  if admitted : proof.Admitted then some (proof.certificate admitted).erase else none

/-- Check the written D proof and replay its generated C1 forest. -/
def Proof.verify {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    (proof : Proof X s A) : Option (PLift (CheckedTyping X.sharpen s.sharpen (A.sharpen n))) :=
  proof.sharpenForest.bind Verify.verifyTyping

/-- Every D proof satisfying its local guard premises generates a successful replay. -/
theorem Proof.sharpen_complete {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    {proof : Proof X s A} (admitted : proof.Admitted) : proof.verify.isSome = true := by
  simpa [Proof.verify, Proof.sharpenForest, admitted] using Verify.verifyTyping_complete
    (proof.certificate admitted)

/-- Successful replay characterizes admission of the written D deductions. -/
theorem Proof.verify_iff_admitted {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    {proof : Proof X s A} : proof.verify.isSome = true ↔ proof.Admitted := by
  refine ⟨?_, Proof.sharpen_complete⟩
  intro accepted
  by_cases admitted : proof.Admitted
  · exact admitted
  · simp [Proof.verify, Proof.sharpenForest, admitted] at accepted

/-- A successful check yields the translated term at the exact translated display
in a valid C1 context, and the negative parameters and positive conclusion of G §1. -/
theorem Proof.sharpen_sound {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    {proof : Proof X s A} (accepted : proof.verify.isSome = true) :
    X.params.Negative ∧ Polarized .positive A ∧ CheckedTyping X.sharpen s.sharpen (A.sharpen n) :=
  ⟨X.params.negative, A.polarized .positive, (proof.verify.get accepted).down⟩

/-- An accepted reindexing carries the typed map given by its written shape tuple,
with the entire ordinary telescope retained. -/
theorem Proof.reindex_map {X : Probe S k n} {s : Coordinate S k n} {A : Display S k}
    (proof : Proof X s A) (σ : ShapeTuple l k) (guard : Tope l)
    (accepted : (proof.reindex σ guard).verify.isSome = true) :
    TypedMap X.sharpen (X.onShapes σ guard).sharpen (X.shapeSubstitution σ) := by
  have admitted := Proof.verify_iff_admitted.mp accepted
  have source := Proof.sharpen_sound (Proof.sharpen_complete admitted.1)
  exact X.typedShapeMap σ guard source.2.2.valid admitted.2

end RzkCore.DiagramCalculus
