import RzkCore.C1.Verify

/-!
# Dependent display symbols

The directed-root symbol and arity fragment of Phase III D §§1–3, reading
edition `d63a8df`, specification `8c97f8ab716bc372`. A signature is an
ordered sequence of display declarations, each over a level-zero telescope
of the preceding language with empty shapes. This fragment includes unit,
the marked display and family, symbol pulls and ordinary product displays.
Argument coordinates are local variables, the unit point and marked lines.
The resulting C1 forests use exact annotated applications and decoding.
-/

namespace RzkCore.DiagramCalculus.DependentFrame

open C1 Judgment Verify

/-- Coordinates refer to the ordinary telescope, independently of frame positions. -/
inductive Coordinate (k n : Nat) where
  | var (i : Fin n)
  | star
  | line (point : IntervalExpr k)

/-- Source displays name earlier symbols and give an ordered list of coordinates. -/
inductive Display (symbols k : Nat) : Nat → Type where
  | unit : Display symbols k n
  | marked : Display symbols k n
  | family (point : Coordinate k n) : Display symbols k n
  | pull (symbol : Fin symbols) (arguments : List (Coordinate k n)) : Display symbols k n
  | pi (domain : Display symbols k n) (body : Display symbols k (n + 1)) : Display symbols k n

/-- Each entry is displayed over the ordinary coordinates before it. -/
inductive Telescope (symbols k : Nat) : Nat → Type where
  | nil : Telescope symbols k 0
  | snoc : Telescope symbols k n → Display symbols k n → Telescope symbols k (n + 1)

/-- The head declaration sees precisely the prefix of symbols. -/
inductive Signature : Nat → Type where
  | nil : Signature 0
  | snoc (prior : Signature symbols) (arity : Telescope symbols 0 n) : Signature (symbols + 1)

def Coordinate.sharpen (symbols : Nat) : Coordinate k n → Term k (symbols + n)
  | .var i => .var (Fin.natAdd symbols i)
  | .star => .star
  | .line point => .line point

/-- Structural comparisons on the type and term constructors produced below.
Success supplies literal equality at the written levels, including on binders. -/
private abbrev Leveled (scope : Scope mode) := (level : Nat) × Ty IntervalExpr Tope scope level

mutual

private def matchType : {mode : Mode} → {scope : Scope mode} → {l m : Nat} →
    (A : Ty IntervalExpr Tope scope l) → (B : Ty IntervalExpr Tope scope m) →
    Option (PLift ((⟨l, A⟩ : Leveled scope) = ⟨m, B⟩))
  | _, _, _, _, .unit, B => match B with
    | .unit => some ⟨rfl⟩
    | _ => none
  | _, _, _, _, .marked, B => match B with
    | .marked => some ⟨rfl⟩
    | _ => none
  | _, _, _, _, .family t, B => match B with
    | .family u => do
      let ⟨equal⟩ ← matchTerm t u
      pure ⟨by cases equal; rfl⟩
    | _ => none
  | _, _, _, _, .universe l, B => match B with
    | .universe m => if h : l = m then some ⟨by cases h; rfl⟩ else none
    | _ => none
  | _, _, _, _, .el l t, B => match B with
    | .el m u => do
      if h : l = m then
        let ⟨equal⟩ ← matchTerm t u
        pure ⟨by cases h; cases equal; rfl⟩
      else none
    | _ => none
  | _, _, _, _, .pi binder, B => match B with
    | .pi other => do
      let ⟨same⟩ ← matchBinder binder other
      pure ⟨by cases same; rfl⟩
    | _ => none
  | _, _, _, _, _, _ => none
termination_by structural _ _ _ _ A _ => A

private def matchBinder : {mode : Mode} → {scope : Scope mode} →
    {l m l' m' : Nat} → (b : Binder IntervalExpr Tope scope l m) →
    (b' : Binder IntervalExpr Tope scope l' m') →
    Option (PLift ((⟨l, m, b⟩ : (i : Nat) × (j : Nat) × Binder IntervalExpr Tope scope i j) =
      ⟨l', m', b'⟩))
  | _, _, _, _, _, _, .mk A B, .mk A' B' => do
    let ⟨domains⟩ ← matchType A A'
    let ⟨bodies⟩ ← matchType B B'
    pure ⟨by cases domains; cases bodies; rfl⟩
termination_by structural _ _ _ _ _ _ b _ => b

private def matchTerm : {mode : Mode} → {scope : Scope mode} →
    (t : Tm IntervalExpr Tope scope) → (u : Tm IntervalExpr Tope scope) →
    Option (PLift (t = u))
  | _, _, .var i, u => match u with
    | .var j => if h : i = j then some ⟨congrArg Tm.var h⟩ else none
    | _ => none
  | _, _, .star, u => match u with
    | .star => some ⟨rfl⟩
    | _ => none
  | _, _, .line r, u => match u with
    | .line s => if h : r = s then some ⟨congrArg Tm.line h⟩ else none
    | _ => none
  | _, _, .app binder f a, u => match u with
    | .app other g b => do
      let ⟨same⟩ ← matchBinder binder other
      let ⟨functions⟩ ← matchTerm f g
      let ⟨arguments⟩ ← matchTerm a b
      pure ⟨by cases same; cases functions; cases arguments; rfl⟩
    | _ => none
  | _, _, _, _ => none
termination_by structural _ _ t _ => t

end

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

private structure Formed (Γ : Block k n) (level : Nat) where
  type : TypeAt k n level
  forest : Forest [.form Γ type]

private structure Typed (Γ : Block k n) (term : Term k n) where
  level : Nat
  type : TypeAt k n level
  forest : Forest [.typing Γ term type]

private def lookup {Γ : Block k n} (valid : Forest [.valid Γ]) (i : Fin n) :
    Typed Γ (.var i) :=
  ⟨_, _, .cons (.lookup i) valid .nil⟩

private def Coordinate.compile {Γ : Block k (symbols + n)}
    (valid : Forest [.valid Γ]) (t : Coordinate k n) :
    Typed Γ (t.sharpen symbols) :=
  match t with
  | .var i => lookup valid (Fin.natAdd symbols i)
  | .star => ⟨0, .unit, .cons .star (leaf .unit) .nil⟩
  | .line _ => ⟨0, .marked, .cons .line (leaf .marked) .nil⟩

private def Typed.atType {Γ : Block k n} {t : Term k n} (typed : Typed Γ t)
    (expected : TypeAt k n expectedLevel) : Option (Forest [.typing Γ t expected]) := do
  let ⟨actualLevel, actual, forest⟩ := typed
  let ⟨same⟩ ← matchType actual expected
  pure (by cases same; exact forest)

/-- Follow exactly the written product spine, inserting each argument before
reading the next binder. The terminal type must be the level-zero universe. -/
def applyCode (A : TypeAt k n level) (code : Term k n) :
    List (Term k n) → Option (Term k n)
  | [] => match A with
    | .universe 0 => some code
    | _ => none
  | a :: rest => match A with
    | .pi (.mk domain body) =>
      applyCode (body.subst (Substitution.single a)) (.app (.mk domain body) code a) rest
    | _ => none

theorem applyCode_subst (A : TypeAt k n level) (code : Term k n)
    (arguments : List (Term k n)) (σ : RawMap k n l m) :
    applyCode (A.subst σ) (code.subst σ) (arguments.map (fun a => a.subst σ)) =
      (applyCode A code arguments).map (fun t => t.subst σ) := by
  induction arguments generalizing level A code with
  | nil =>
    cases A with
    | «universe» u => cases u <;> rfl
    | _ => rfl
  | cons a rest ih =>
    cases A with
    | pi label =>
      obtain ⟨domain, body⟩ := label
      change applyCode ((body.subst σ.bind).subst (Substitution.single (a.subst σ)))
        ((Tm.app (.mk domain body) code a).subst σ) (rest.map (fun t => t.subst σ)) = _
      rw [← Ty.subst_single]
      exact ih _ _
    | _ => rfl

private def compileArguments {Γ : Block k n} (valid : Forest [.valid Γ])
    (fn : Typed Γ code) (arguments : List ((t : Term k n) × Typed Γ t)) :
    Option ((t : Term k n) × Forest [.typing Γ t (.universe 0)]) :=
  match arguments, fn with
  | [], ⟨_, .universe 0, forest⟩ => some ⟨code, forest⟩
  | ⟨a, arg⟩ :: rest, ⟨_, .pi (.mk A B), forest⟩ => do
    let typed ← arg.atType A
    let app : Typed Γ (.app (.mk A B) code a) :=
      ⟨_, _, .cons .app (prepend valid (prepend forest typed)) .nil⟩
    compileArguments valid app rest
  | _, _ => none

private theorem compileArguments_code {Γ : Block k n} (valid : Forest [.valid Γ])
    (fn : Typed Γ code) (arguments : List ((t : Term k n) × Typed Γ t)) (out)
    (h : compileArguments valid fn arguments = some out) :
    applyCode fn.type code (arguments.map (fun a => a.1)) = some out.1 := by
  induction arguments generalizing code with
  | nil =>
    obtain ⟨level, A, forest⟩ := fn
    cases A with
    | «universe» u =>
      cases u with
      | zero =>
        simp only [compileArguments, Option.some.injEq] at h
        exact congrArg (fun o => some o.1) h
      | succ _ => simp [compileArguments] at h
    | _ => simp [compileArguments] at h
  | cons a tail ih =>
    obtain ⟨a, arg⟩ := a
    obtain ⟨level, A, forest⟩ := fn
    cases A with
    | pi label =>
      obtain ⟨A, B⟩ := label
      simp only [compileArguments] at h
      cases ht : arg.atType A with
      | none => simp [ht] at h
      | some typed =>
        rw [ht] at h
        exact ih _ h
    | «universe» u => cases u <;> simp [compileArguments] at h
    | _ => simp [compileArguments] at h

/-- A written symbol instance. Arguments are read in order, with each previous
coordinate inserted before checking the next one. -/
structure Pull (symbols k n : Nat) where
  symbol : Fin symbols
  arguments : List (Coordinate k n)

private def framePosition (i : Fin symbols) (n : Nat) : Fin (symbols + n) :=
  Fin.castAdd n i

private def Pull.compileCode {Γ : Block k (symbols + n)} (valid : Forest [.valid Γ])
    (pull : Pull symbols k n) :
    Option ((t : Term k (symbols + n)) × Forest [.typing Γ t (.universe 0)]) :=
  compileArguments valid (lookup valid (framePosition pull.symbol n))
    (pull.arguments.map (fun arg => ⟨arg.sharpen symbols, arg.compile valid⟩))

/-- Sharpen the written instance using the actual code declaration in the block. -/
def Pull.code (pull : Pull symbols k n) (Γ : Block k (symbols + n)) :
    Option (Term k (symbols + n)) :=
  let i := framePosition pull.symbol n
  applyCode (Γ.lookup i).type (.var i) (pull.arguments.map (Coordinate.sharpen symbols))

def Pull.sharpen (pull : Pull symbols k n) (Γ : Block k (symbols + n)) :
    Option (TypeAt k (symbols + n) 0) :=
  (pull.code Γ).map (Ty.el 0)

private def Display.compile : {n : Nat} → {Γ : Block k (symbols + n)} →
    Forest [.valid Γ] → Display symbols k n → Option (Formed Γ 0)
  | _, _, _, .unit => some ⟨.unit, leaf .unit⟩
  | _, _, _, .marked => some ⟨.marked, leaf .marked⟩
  | _, _, valid, .family point => do
    let typing ← (point.compile (symbols := symbols) valid).atType .marked
    pure ⟨.family (point.sharpen symbols), .cons .family typing .nil⟩
  | n, _, valid, .pull symbol arguments => do
    let ⟨code, typing⟩ ← (Pull.mk symbol arguments : Pull symbols k n).compileCode valid
    pure ⟨.el 0 code, .cons .elForm typing .nil⟩
  | _, _, valid, .pi domain body => do
    let A ← compile (symbols := symbols) valid domain
    let extended := Forest.cons .snoc (prepend valid A.forest) .nil
    let B ← compile (symbols := symbols) extended body
    pure ⟨.pi (.mk A.type B.type), .cons .pi (prepend A.forest B.forest) .nil⟩

/-- A formed block together with its independent replay request. -/
structure CompiledBlock (k n : Nat) where
  block : Block k n
  forest : Forest [.valid block]

private inductive FormedTelescope (frame : Block k symbols) :
    {n : Nat} → Block k (symbols + n) → Type where
  | nil : FormedTelescope frame (n := 0) frame
  | snoc {Γ : Block k (symbols + n)} (prior : FormedTelescope frame Γ)
      (display : Formed Γ 0) : FormedTelescope frame (n := n + 1) (Γ.snoc display.type)

private def FormedTelescope.close {frame : Block k symbols} :
    {n : Nat} → {Γ : Block k (symbols + n)} → FormedTelescope frame (n := n) Γ →
    Formed Γ 1 → Formed frame 1
  | 0, _, .nil, body => body
  | _ + 1, _, .snoc prior A, body =>
    prior.close ⟨.pi (.mk A.type body.type),
      .cons .pi (prepend A.forest body.forest) .nil⟩

private structure CompiledTelescope (frame : Block k symbols) (n : Nat) where
  block : CompiledBlock k (symbols + n)
  formed : FormedTelescope frame block.block

private def Telescope.compile (frame : CompiledBlock k symbols) :
    {n : Nat} → Telescope symbols k n → Option (CompiledTelescope frame.block n)
  | _, .nil => some ⟨frame, .nil⟩
  | _, .snoc prior display => do
    let compiled ← prior.compile frame
    let A ← display.compile compiled.block.forest
    pure ⟨⟨compiled.block.block.snoc A.type,
      .cons .snoc (prepend compiled.block.forest A.forest) .nil⟩, .snoc compiled.formed A⟩

def Coordinate.onShapes (σ : ShapeTuple l k) : Coordinate k n → Coordinate l n
  | .var i => .var i
  | .star => .star
  | .line point => .line (point.subst σ)

def Display.onShapes (σ : ShapeTuple l k) : {n : Nat} → Display symbols k n → Display symbols l n
  | _, .unit => .unit
  | _, .marked => .marked
  | _, .family point => .family (point.onShapes σ)
  | _, .pull symbol arguments => .pull symbol (arguments.map (Coordinate.onShapes σ))
  | _, .pi domain body => .pi (domain.onShapes σ) (body.onShapes σ)

def Telescope.onShapes (σ : ShapeTuple l k) :
    {n : Nat} → Telescope symbols k n → Telescope symbols l n
  | _, .nil => .nil
  | _, .snoc prior display => .snoc (prior.onShapes σ) (display.onShapes σ)

/-- Generate each level-one declaration at its actual prefix. The directed
ambient block is the frame weakened from empty shapes. -/
def Signature.compile (guard : Tope k) :
    {symbols : Nat} → Signature symbols → Option (CompiledBlock k symbols)
  | _, .nil => some ⟨.empty guard, leaf .empty⟩
  | _, .snoc prior arity => do
    let base ← prior.compile guard
    let domains ← (arity.onShapes (Fin.elim0 : ShapeTuple k 0)).compile base
    let product := domains.formed.close ⟨.universe 0, leaf .universeForm⟩
    pure ⟨base.block.snoc product.type, .cons .snoc (prepend base.forest product.forest) .nil⟩

/-- Compile a parameter probe over the declarations of the given signature. -/
def Signature.probe (signature : Signature symbols) (guard : Tope k)
    (parameters : Telescope symbols k n) : Option (CompiledBlock k (symbols + n)) := do
  let frame ← signature.compile guard
  let compiled ← parameters.compile frame
  pure compiled.block

theorem CompiledBlock.valid_of_replay (compiled : CompiledBlock k n)
    (accepted : compiled.forest.replay.isSome = true) : Valid compiled.block :=
  ((compiled.forest.replay.get (by simpa using accepted)).down).1

/-- Compare a compiled probe with an explicitly written C1 block. Success
identifies every declaration in its own prefix, including all annotations. -/
def CompiledBlock.matches (compiled : CompiledBlock k n) (expected : Block k n) :
    Option (PLift (compiled.block = expected)) := do
  if guard : compiled.block.guard = expected.guard then
    let ⟨entries⟩ ← compare compiled.block.telescope expected.telescope
    pure ⟨by
      have blocks : ∀ (Γ Δ : Block k n), Γ.guard = Δ.guard → Γ.telescope = Δ.telescope → Γ = Δ :=
        fun ⟨_, _⟩ ⟨_, _⟩ h₁ h₂ => by cases h₁; cases h₂; rfl
      exact blocks _ _ guard entries⟩
  else none
where
  compare : {m : Nat} → (ts us : C1.Telescope IntervalExpr Tope (root k 0) m) →
      Option (PLift (ts = us))
    | _, .nil, .nil => some ⟨rfl⟩
    | _, .snoc prior A, .snoc earlier B => do
      let ⟨equal⟩ ← compare prior earlier
      let ⟨type⟩ ← matchType A B
      pure ⟨by cases equal; cases type; rfl⟩

/-- The forest checks the ambient probe and the decoding of the exact sharpened code. -/
structure PullCertificate (Γ : Block k (symbols + n)) (pull : Pull symbols k n) where
  code : Term k (symbols + n)
  computes : pull.code Γ = some code
  forest : Forest [.valid Γ, .form Γ (.el 0 code)]

def Pull.certificate (pull : Pull symbols k n) (probe : CompiledBlock k (symbols + n)) :
    Option (PullCertificate probe.block pull) :=
  match h : pull.compileCode probe.forest with
  | none => none
  | some ⟨code, typed⟩ =>
    some ⟨code, by
      unfold Pull.compileCode at h
      have equal := compileArguments_code probe.forest _ _ _ h
      simp only [List.map_map] at equal
      exact equal,
      prepend probe.forest (.cons .elForm typed .nil)⟩

def PullCertificate.verify (certificate : PullCertificate Γ pull) :
    Option (PLift (CheckedForm Γ (.el 0 certificate.code))) :=
  verifyDecoding certificate.forest

theorem PullCertificate.verify_sound {Γ : Block k (symbols + n)} {pull : Pull symbols k n}
    (certificate : PullCertificate Γ pull) (accepted : certificate.verify.isSome = true) :
    pull.sharpen Γ = some (.el 0 certificate.code) ∧ CheckedForm Γ (.el 0 certificate.code) :=
  ⟨by simp [Pull.sharpen, certificate.computes], verifyDecoding_sound accepted⟩

/-- A map keeps the frame and replaces the ordinary coordinates by a written list. -/
structure ArgumentMap (k n l m : Nat) where
  shapes : ShapeTuple l k
  coordinates : Fin n → Coordinate l m

def Coordinate.reindex (σ : ArgumentMap k n l m) : Coordinate k n → Coordinate l m
  | .var i => σ.coordinates i
  | .star => .star
  | .line point => .line (point.subst σ.shapes)

def ArgumentMap.sharpen (σ : ArgumentMap k n l m) (symbols : Nat) :
    RawMap k (symbols + n) l (symbols + m) :=
  .root σ.shapes (Fin.addCases (fun i => Tm.var (framePosition i m))
    (fun i => (σ.coordinates i).sharpen symbols))

private theorem Coordinate.sharpen_reindex (t : Coordinate k n)
    (σ : ArgumentMap k n l m) (symbols : Nat) :
    (t.reindex σ).sharpen symbols = (t.sharpen symbols).subst (σ.sharpen symbols) := by
  cases t with
  | var i =>
    change (σ.coordinates i).sharpen symbols =
      @Fin.addCases symbols n (fun _ => Term l (symbols + m))
        (fun j => .var (framePosition j m)) (fun j => (σ.coordinates j).sharpen symbols)
        (Fin.natAdd symbols i)
    rw [Fin.addCases_right]
  | star => rfl
  | line => rfl

def Pull.reindex (pull : Pull symbols k n) (σ : ArgumentMap k n l m) : Pull symbols l m :=
  ⟨pull.symbol, pull.arguments.map (Coordinate.reindex σ)⟩

/-- Exact typing of the retained frame coordinates at their image declarations.
This is the lookup condition on the fixed part of a list between actual probes. -/
def ArgumentMap.PreservesFrame (σ : ArgumentMap k n l m) (Γ : Block k (symbols + n))
    (Δ : Block l (symbols + m)) : Prop :=
  ∀ i : Fin symbols, Δ.lookup (framePosition i m) =
    ⟨(Γ.lookup (framePosition i n)).level,
      (Γ.lookup (framePosition i n)).type.subst (σ.sharpen symbols)⟩

/-- Sharpening commutes with cut along a frame-preserving list. This is a literal
equality of C1 syntax, including the successively instantiated annotations. -/
theorem Pull.sharpen_reindex (pull : Pull symbols k n) (σ : ArgumentMap k n l m)
    {Γ : Block k (symbols + n)} {Δ : Block l (symbols + m)}
    (fixed : σ.PreservesFrame Γ Δ) :
    (pull.reindex σ).sharpen Δ = (pull.sharpen Γ).map (fun A => A.subst (σ.sharpen symbols)) := by
  have code : (pull.reindex σ).code Δ =
      (pull.code Γ).map (fun t => t.subst (σ.sharpen symbols)) := by
    change applyCode (Δ.lookup (framePosition pull.symbol m)).type
        (.var (framePosition pull.symbol m))
        ((pull.reindex σ).arguments.map (Coordinate.sharpen symbols)) = _
    rw (config := { transparency := .default }) [fixed pull.symbol]
    have retained : (Tm.var (framePosition pull.symbol n) : Term k (symbols + n)).subst
        (σ.sharpen symbols) = .var (framePosition pull.symbol m) := by
      change @Fin.addCases symbols n (fun _ => Term l (symbols + m))
        (fun j => .var (framePosition j m)) (fun j => (σ.coordinates j).sharpen symbols)
        (Fin.castAdd n pull.symbol) = .var (framePosition pull.symbol m)
      exact Fin.addCases_left pull.symbol
    rw (config := { transparency := .default }) [← retained]
    have args : (pull.reindex σ).arguments.map (Coordinate.sharpen symbols) =
        (pull.arguments.map (Coordinate.sharpen symbols)).map
          (fun t => t.subst (σ.sharpen symbols)) := by
      simp only [Pull.reindex, List.map_map]
      congr 1
      funext argument
      exact argument.sharpen_reindex σ symbols
    rw [args]
    exact applyCode_subst _ _ _ _
  unfold Pull.sharpen
  rw [code, Option.map_map, Option.map_map]
  rfl

/-- A checked pull stays formed at its reindexed syntax along a typed map. -/
theorem PullCertificate.reindex_sound {Γ : Block k (symbols + n)} {Δ : Block l (symbols + m)}
    {pull : Pull symbols k n} (certificate : PullCertificate Γ pull)
    (accepted : certificate.verify.isSome = true) (σ : ArgumentMap k n l m)
    (fixed : σ.PreservesFrame Γ Δ) (typed : TypedMap Γ Δ (σ.sharpen symbols)) :
    (pull.reindex σ).sharpen Δ = some ((Ty.el 0 certificate.code).subst (σ.sharpen symbols)) ∧
      CheckedForm Δ ((Ty.el 0 certificate.code).subst (σ.sharpen symbols)) := by
  obtain ⟨expanded, formed⟩ := certificate.verify_sound accepted
  exact ⟨by rw [pull.sharpen_reindex σ fixed, expanded]; rfl, formed.subst typed⟩

end RzkCore.DiagramCalculus.DependentFrame
