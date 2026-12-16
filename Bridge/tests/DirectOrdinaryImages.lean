import RzkBridge.DirectCubePrescription
import RzkBridge.TotalGuardObstruction

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.IntervalObstruction

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (large : μ.IsInaccessible)

private def redex := Expr.app (.lam A (.var 0)) x
private def replace : TermSubst
  | 1 => redex
  | i => .var i

-- Reconstruct the hint from the code variable in the annotation, including
-- after shifts and identifications of variables in a further test.
private def hints : Terms.Hints := fun _ e =>
  match e with
  | .app (.lam (.var j) (.var 0)) (.var _) => some (.var j, .var (j+1))
  | _ => none

private theorem code {Δ : TyCtx} {i : ℕ} (e : Δ[i]? = some (.id, U)) :
    Form (L := L) K Δ (.var i) .zero :=
  .basic ((PrincipalLevel.var e).universeType zero)

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil
    (.basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)))
    (code K (i := 0) rfl)) (code K (i := 1) rfl)

private theorem redexTyping {keys : Terms.Hints} (key : keys Γ.types redex = some (A, .var 3)) :
    Terms.Typing (L := L) K keys Γ.cubes Γ.types redex A :=
  .app (code K (i := 2) rfl) (code K (i := 3) rfl)
    (.lam (code K (i := 2) rfl) (code K (i := 3) rfl) (.var (i := 0) (A := A) rfl))
    (.var (i := 1) (A := .var 0) rfl) (by intro l eq; cases eq) key

private theorem portable :
    Terms.Portable hints hints Γ.cubes Γ.types redex := by
  intro Δ ρ _
  refine ⟨?_, trivial, trivial⟩
  intro D C key
  change some (A, Expr.var 3) = some (D, C) at key
  cases key
  rfl

private theorem fits :
    OrdinaryImages.Fits (L := L) K hints Γ.cubes Γ.types Γ.types replace := by
  intro i B e
  match i with
  | 0 => cases e; exact ⟨.var (i := 0) (A := .var 1) rfl, by intro _ _ _; trivial, by nofun⟩
  | 1 => cases e; exact ⟨redexTyping K rfl, portable, by nofun⟩
  | 2 => cases e; refine ⟨.var (i := 2) (A := U) rfl, by intro _ _ _; trivial, ?_⟩
         intro l eq
         cases eq
         exact ⟨2, rfl, rfl⟩
  | i + 3 => cases e

-- Use the nonidentity endpoint inclusion as the shape base map. The
-- new ordinary evaluator reads the redex, and the old local reader
-- cannot construct any assignment with this image.
private theorem endpointImages :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ Shapes.base Γ.cubes Γ.topes)
      (q : F.1 ⟶ Shapes.base Γ.cubes (left :: Γ.topes)),
      telescope (L := L) K large (Shapes.base Γ.cubes Γ.topes) Γ.types = some G ∧
      telescope (L := L) K large (Shapes.base Γ.cubes (left :: Γ.topes)) Γ.types = some F ∧
      σ ≫ p = q ≫ Shapes.face Γ left ∧
      (∃ z, slot G 1 = some z ∧
        Terms.run (L := L) K large hints Γ.types F redex = some (pull σ z)) ∧
      ∀ (rows : Horizontal.Points (Γ.withFace left) F.1)
        (f : F.1 ⟶ LocalBranches.origin G.2),
        LocalBranches.assign F rows G.2 f replace = none := by
  obtain ⟨G, F, σ, p, q, e, e', _, _, sq, move, images⟩ :=
    (fits K).over (large := large) (tel K) (tel K) (Shapes.face Γ left)
  obtain ⟨G', hit, _, _, vars⟩ := (tel K).compute (hμ := large) (Shapes.base Γ.cubes Γ.topes)
  have eq := Option.some.inj (hit.symm.trans e)
  subst G'
  obtain ⟨_, z, _, _, lookup⟩ := vars (i := 1) (A := .var 0) rfl
  have run := images.here move.dst lookup
  refine ⟨G, F, σ, p, q, e, e', sq, ⟨z, lookup, run⟩, ?_⟩
  intro rows f
  cases h : LocalBranches.assign F rows G.2 f replace with
  | none => rfl
  | some τ =>
    have impossible := ((LocalBranches.assign_iff (G := G)).mp h).2 lookup
    change none = some (pull τ z).2 at impossible
    cases impossible

private theorem restriction :
    Restricted.Rule (L := L) K large hints (Shapes.faces (L := L) K large)
      Shapes.base Γ A left x .zero :=
  Shapes.restriction (tel K) rfl rfl (code K (i := 2) rfl)
    (.term (.var (i := 1) (A := .var 0) rfl))

-- The redex becomes the actual boundary prescription after substitution.
private theorem movedRestriction :
    let I := Shapes.combined (L := L) K large hints
    let R := Expr.restrict A left redex
    let j := Judgment.isType Γ R .zero
    let k := Judgment.subType Γ R A (.lam R (.var 0))
    (Derivable L j ∧ I.Valid j) ∧ (Derivable L k ∧ I.Valid k) := by
  have h := Shapes.actionSoundOfImages (restriction K large) (tel K) (fits K) (by trivial)
  exact ⟨h.1.2.2, h.2.2.2⟩

-- The typed lift preserves the newest variable and computes the weakened
-- redex at an earlier slot of the extended telescope. On the actual
-- chart the old reader accepts the identity and rejects the lift.
private theorem liftedRestriction :
    let R := Expr.restrict A left x
    let R' := Expr.restrict A left redex
    let target := (Modality.id, R') :: Γ.types
    CheckedTermSubst L (Γ.withTerm R) target replace.lift ∧
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1) (o : Restricted.Output G) (z : Entry μ G.1),
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base Γ G A left x =
        some o ∧
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base Γ F A left redex =
        some (o.reindex τ) ∧
      slot G 1 = some z ∧
      let o' := o.reindex (F := F) τ
      let k := ((ordinalComprehension μ).square τ o.restricted).map
      IsPullback k o'.restricted.display.proj o.restricted.display.proj τ ∧
      Terms.run (L := L) K large hints target (push F o'.restricted) (.var 0) =
        some (pull k (top o.restricted)) ∧
      Terms.run (L := L) K large hints target (push F o'.restricted) (redex.renameTerm Nat.succ) =
        some (pull k (pull o.restricted.display.proj z)) ∧
      (∃ rows : Horizontal.Points (Γ.withTerm R') (push F o'.restricted).1,
        LocalBranches.assign (push F o'.restricted) rows (push F o'.restricted).2
          (LocalBranches.projection (push F o'.restricted).2) Expr.var = some (𝟙 _) ∧
        LocalBranches.assign (push F o'.restricted) rows (push G o.restricted).2
          (k ≫ LocalBranches.projection (push G o.restricted).2) replace.lift = none) ∧
      ∀ {D : BisimplicialSet.{0}} (g : D ⟶ (push F o'.restricted).1),
        o'.testForget g ≫ ((ordinalComprehension μ).square τ o.ambient).map =
          o.testForget (g ≫ k) := by
  obtain ⟨typed, G, F, τ, o, e, f, _, source, target, square, slots, images, forget⟩ :=
    RestrictedLift.ofImages (restriction K large) (tel K) (fits K) (by trivial)
  obtain ⟨G', hit, _, _, vars⟩ := (tel K).compute (hμ := large) (Shapes.base Γ.cubes Γ.topes)
  have eq := Option.some.inj (hit.symm.trans e)
  subst G'
  obtain ⟨_, z, _, _, lookup⟩ := vars (i := 1) (A := .var 0) rfl
  have old := (Renames.drop G o.restricted) lookup
  refine ⟨typed, G, F, τ, o, z, source, target, lookup, square,
    images.here slots (i := 0) (z := top o.restricted) rfl, images.here slots old, ?_, forget⟩
  let p := (Shapes.points Γ).pull (Shapes.dropTo F (Shapes.root f).1)
  let rows := LocalBranches.weakenPoints p (.restrict A left redex) (o.reindex τ).restricted
  let k := ((ordinalComprehension μ).square τ o.restricted).map
  refine ⟨rows, LocalBranches.assign_id, ?_⟩
  cases h : LocalBranches.assign _ rows _ (k ≫ LocalBranches.projection (push G o.restricted).2)
      replace.lift with
  | none => rfl
  | some k =>
    have impossible := ((LocalBranches.assign_iff (G := push G o.restricted)).mp h).2 old
    change none = some _ at impossible
    cases impossible

-- The weakening map projects away a new interval coordinate. The guard
-- selects the old coordinate, now at index one, on the changed shape base.
private def projectCube : CubeSubst [.interval, .interval] Γ.cubes :=
  CubeSubst.weaken .interval [.interval]

private def changedGuard : Tope := .eq (.var 1) .zero

private theorem mixedRestriction :
    let δ := Γ.substCube projectCube
    let R := Expr.restrict A left x
    let R' := Expr.restrict A changedGuard redex
    let target := (Modality.id, R') :: Γ.types
    left.subst projectCube = changedGuard ∧ changedGuard ≠ left ∧
    CheckedTermSubst L (δ.withTerm (R.substCube projectCube)) target
      (replace.reindexCube projectCube).lift ∧
    ∃ (G W : Tel μ) (τ : W.1 ⟶ G.1) (o : Restricted.Output G) (z : Entry μ G.1),
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base Γ G A left x =
        some o ∧
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base δ W
        ((A.substTerm Γ.cubes replace).substCube projectCube)
        changedGuard ((x.substTerm Γ.cubes replace).substCube projectCube) = some (o.reindex τ) ∧
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base δ W
        ((A.substCube projectCube).substTerm δ.cubes (replace.reindexCube projectCube)) changedGuard
        ((x.substCube projectCube).substTerm δ.cubes (replace.reindexCube projectCube)) = some (o.reindex τ) ∧
      slot G 1 = some z ∧
      let o' := o.reindex (F := W) τ
      let k := ((ordinalComprehension μ).square τ o.restricted).map
      IsPullback k o'.restricted.display.proj o.restricted.display.proj τ ∧
      Terms.run (L := L) K large hints target (push W o'.restricted) (.var 0) =
        some (pull k (top o.restricted)) ∧
      Terms.run (L := L) K large hints target (push W o'.restricted) (redex.renameTerm Nat.succ) =
        some (pull k (pull o.restricted.display.proj z)) ∧
      (∃ rows : Horizontal.Points (δ.withTerm R') (push W o'.restricted).1,
        LocalBranches.assign (push W o'.restricted) rows (push W o'.restricted).2
          (LocalBranches.projection (push W o'.restricted).2) Expr.var = some (𝟙 _) ∧
        LocalBranches.assign (push W o'.restricted) rows (push G o.restricted).2
          (k ≫ LocalBranches.projection (push G o.restricted).2) (replace.reindexCube projectCube).lift = none) ∧
      ∀ {D : BisimplicialSet.{0}} (g : D ⟶ (push W o'.restricted).1),
        o'.testForget g ≫ ((ordinalComprehension μ).square τ o.ambient).map =
          o.testForget (g ≫ k) := by
  obtain ⟨typed, G, _, W, τ, σ, o, e, _, w, _, _, _, _, source, first, second, square, slots, images, forget⟩ :=
    CubePrescription.mixed (large := large) (γ := Γ) (φ := left) projectCube
      (tel K) (tel K) rfl rfl (code K (i := 2) rfl)
      (.var (i := 1) (A := .var 0) rfl) (fits K) (by trivial)
  obtain ⟨G', hit, _, _, vars⟩ := (tel K).compute (hμ := large) (Shapes.base Γ.cubes Γ.topes)
  have same := Option.some.inj (hit.symm.trans e)
  subst G'
  obtain ⟨_, z, _, _, lookup⟩ := vars (i := 1) (A := .var 0) rfl
  have old := (Renames.drop G o.restricted) lookup
  refine ⟨rfl, by decide, typed, G, W, σ ≫ τ, o, z, source, first, second, lookup, square,
    images.here slots (i := 0) (z := top o.restricted) rfl, images.here slots old, ?_, forget⟩
  let p := (Shapes.points (Γ.substCube projectCube)).pull (Shapes.dropTo W (Shapes.root w).1)
  let rows := LocalBranches.weakenPoints p (.restrict A changedGuard redex) (o.reindex (σ ≫ τ)).restricted
  let k := ((ordinalComprehension μ).square (σ ≫ τ) o.restricted).map
  refine ⟨rows, LocalBranches.assign_id, ?_⟩
  cases failed : LocalBranches.assign _ rows _ (k ≫ LocalBranches.projection (push G o.restricted).2)
      (replace.reindexCube projectCube).lift with
  | none => rfl
  | some _ =>
    have impossible := ((LocalBranches.assign_iff (G := push G o.restricted)).mp failed).2 old
    change none = some _ at impossible
    cases impossible

private def changedRight : Tope := .eq (.var 1) .one

private def changedFace : Tope := .disj changedGuard changedRight

-- The two different variables are pasted on the disjoint endpoints of the
-- selected face. The new coordinate moves both endpoint names, and the
-- ordinary image replaces only the left branch.
private theorem mixedPaste :
    let δ := Γ.substCube projectCube
    let R := Expr.restrict A face b
    let R' := Expr.restrict A changedFace (.recOr changedGuard redex changedRight y)
    let target := (Modality.id, R') :: Γ.types
    face.subst projectCube = changedFace ∧ changedFace ≠ face ∧
    left.subst projectCube = changedGuard ∧ changedGuard ≠ left ∧
    right.subst projectCube = changedRight ∧ changedRight ≠ right ∧
    CheckedTermSubst L (δ.withTerm (R.substCube projectCube)) target
      (replace.reindexCube projectCube).lift ∧
    ∃ (G W : Tel μ) (τ : W.1 ⟶ G.1) (o : Restricted.Output G) (z : Entry μ G.1),
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base Γ G A face b =
        some o ∧
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base δ W
        ((A.substTerm Γ.cubes replace).substCube projectCube)
        changedFace ((b.substTerm Γ.cubes replace).substCube projectCube) = some (o.reindex τ) ∧
      Restricted.build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base δ W
        ((A.substCube projectCube).substTerm δ.cubes (replace.reindexCube projectCube)) changedFace
        ((b.substCube projectCube).substTerm δ.cubes (replace.reindexCube projectCube)) = some (o.reindex τ) ∧
      (∃ (c : Restricted.Cut (Shapes.atlas μ) Γ G face)
          (d : Restricted.Cut (Shapes.atlas μ) δ W changedFace) (j : d.F.1 ⟶ c.F.1)
          (u : Horizontal.Cover c.F.1) (v : Horizontal.Cover d.F.1),
        Shapes.faces (L := L) K large Γ G face = some c ∧
        Shapes.faces (L := L) K large δ W changedFace = some d ∧
        IsPullback j d.i c.i τ ∧
        Horizontal.select (Shapes.atlas μ) (Γ.withFace face) c.F left right = some u ∧
        Horizontal.select (Shapes.atlas μ) (δ.withFace changedFace) d.F
          changedGuard changedRight = some v ∧
        Nonempty (Horizontal.Change u v j)) ∧
      slot G 1 = some z ∧
      let o' := o.reindex (F := W) τ
      let k := ((ordinalComprehension μ).square τ o.restricted).map
      IsPullback k o'.restricted.display.proj o.restricted.display.proj τ ∧
      Terms.run (L := L) K large hints target (push W o'.restricted) (.var 0) =
        some (pull k (top o.restricted)) ∧
      Terms.run (L := L) K large hints target (push W o'.restricted) (redex.renameTerm Nat.succ) =
        some (pull k (pull o.restricted.display.proj z)) ∧
      (∃ rows : Horizontal.Points (δ.withTerm R') (push W o'.restricted).1,
        LocalBranches.assign (push W o'.restricted) rows (push W o'.restricted).2
          (LocalBranches.projection (push W o'.restricted).2) Expr.var = some (𝟙 _) ∧
        LocalBranches.assign (push W o'.restricted) rows (push G o.restricted).2
          (k ≫ LocalBranches.projection (push G o.restricted).2) (replace.reindexCube projectCube).lift = none) ∧
      ∀ {D : BisimplicialSet.{0}} (g : D ⟶ (push W o'.restricted).1),
        o'.testForget g ≫ ((ordinalComprehension μ).square τ o.ambient).map =
          o.testForget (g ≫ k) := by
  have rule : Horizontal.Rule (L := L) K hints (Γ.withFace face) left right x y A .zero :=
    ⟨tel K, rfl, code K (i := 2) rfl, .var (i := 1) (A := .var 0) rfl,
      .var (i := 0) (A := .var 1) rfl, rfl, rfl, .assume (.head _)⟩
  have empty : TopeEntails Γ.cubes [right, left, face] .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  obtain ⟨typed, G, _, W, τ, σ, o, e, _, w, _, _, _, covers, source, first, second,
      square, slots, images, forget⟩ :=
    CubePrescription.mixedPaste (large := large) (γ := Γ) (φ := face) projectCube
      (tel K) (tel K) rfl rfl (code K (i := 2) rfl) rule (.inr empty) (fits K)
      (by trivial) (by trivial)
  obtain ⟨c, d, j, srcFace, dstFace, cut, u, v, leftRight, changed, change⟩ := covers
  obtain ⟨G', hit, _, _, vars⟩ := (tel K).compute (hμ := large) (Shapes.base Γ.cubes Γ.topes)
  have same := Option.some.inj (hit.symm.trans e)
  subst G'
  obtain ⟨_, z, _, _, lookup⟩ := vars (i := 1) (A := .var 0) rfl
  have old := (Renames.drop G o.restricted) lookup
  refine ⟨rfl, by decide, rfl, by decide, rfl, by decide, typed, G, W, σ ≫ τ, o, z, source, first,
    second, ⟨c, d, j, u, v, srcFace, dstFace, cut, leftRight, changed, change⟩, lookup, square,
    images.here slots (i := 0) (z := top o.restricted) rfl, images.here slots old, ?_, forget⟩
  let p := (Shapes.points (Γ.substCube projectCube)).pull (Shapes.dropTo W (Shapes.root w).1)
  let rows := LocalBranches.weakenPoints p (.restrict A changedFace (.recOr changedGuard redex changedRight y))
    (o.reindex (σ ≫ τ)).restricted
  let k := ((ordinalComprehension μ).square (σ ≫ τ) o.restricted).map
  refine ⟨rows, LocalBranches.assign_id, ?_⟩
  cases failed : LocalBranches.assign _ rows _ (k ≫ LocalBranches.projection (push G o.restricted).2)
      (replace.reindexCube projectCube).lift with
  | none => rfl
  | some _ =>
    have impossible := ((LocalBranches.assign_iff (G := push G o.restricted)).mp failed).2 old
    change none = some _ at impossible
    cases impossible

private def localHint : Terms.Hints := fun _ e =>
  if e = redex then some (A, .var 3) else none

-- The source application typechecks with this hint table, but a
-- one-slot weakening loses the hint for the renamed image.
private theorem missingWeakenedHint :
    Terms.Typing (L := L) K localHint Γ.cubes Γ.types redex A ∧
      ¬ OrdinaryImages.Fits (L := L) K localHint Γ.cubes Γ.types Γ.types replace := by
  have key : localHint Γ.types redex = some (A, .var 3) := by simp [localHint]
  refine ⟨redexTyping K key, ?_⟩
  intro h
  have p := (h (i := 1) (A := .var 0) rfl).2.1
    (Δ := (.id, A) :: Γ.types) (ρ := Nat.succ) (by intro i l e; exact e)
  have bad := p.1 key
  let moved := redex.substTerm Γ.cubes (fun i => .var (Nat.succ i))
  have neq : moved ≠ redex := by decide
  have miss : localHint ((.id, A) :: Γ.types) moved = none := by
    simp [localHint, neq]
  change localHint ((.id, A) :: Γ.types) moved = _ at bad
  rw [miss] at bad
  cases bad

-- Replace y by a β-redex for x in the prefix, and use that redex again
-- as the restricted head. The prescription itself continues to read x.
private def replaceNewest : TermSubst
  | 0 => redex
  | i + 1 => .var (i + 1)

private theorem fitsNewest :
    OrdinaryImages.Fits (L := L) K hints Γ.cubes Γ.types Γ.types replaceNewest := by
  intro i B hit
  match i with
  | 0 => cases hit; exact ⟨redexTyping K rfl, portable, by nofun⟩
  | 1 => cases hit; exact ⟨.var (i := 1) (A := .var 0) rfl, by intro _ _ _; trivial, by nofun⟩
  | 2 =>
    cases hit
    refine ⟨.var (i := 2) (A := U) rfl, by intro _ _ _; trivial, ?_⟩
    intro l eq
    cases eq
    exact ⟨2, rfl, rfl⟩
  | i + 3 => cases hit

private theorem redexBeta : Terms.Comparison (L := L) K hints Γ.cubes Γ.types redex x A :=
  .piBeta (code K (i := 2) rfl) (code K (i := 3) rfl) (.var (A := A) (i := 0) rfl)
    (.var (i := 1) (A := .var 0) rfl) rfl (by intro l e; cases e) rfl
    (by intro _ _ _; trivial) (by trivial)

private abbrev Prefix :=
  RestrictedLift.PrefixAssignment (L := L) K large hints Γ Γ.types replaceNewest A left x redex

private theorem assignedPrefix : Nonempty (Prefix K large) :=
  RestrictedLift.assignCons (restriction K large) (tel K) (fitsNewest K) (by trivial)
    (redexTyping K rfl) (redexBeta K)

private theorem prefixReads (a : Prefix K large) :
    replaceNewest ≠ Expr.var ∧
    (∃ z, slot a.source 0 = some z ∧
      Terms.run (L := L) K large hints Γ.types a.target redex = some (pull a.prefixMap z)) ∧
    ∀ {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1),
      pull (g ≫ a.map) (top a.output.restricted) = pull g ⟨_, a.leaf.val⟩ ∧
      (slot (push a.source a.output.restricted) 1).map (pull (g ≫ a.map)) =
        (Terms.run (L := L) K large hints Γ.types a.target redex).map (pull g) ∧
      a.output.testForget (g ≫ a.map) =
        g ≫ ((ordinalComprehension μ).pair a.prefixMap a.output.ambient a.ambient).val := by
  obtain ⟨G, e, _, _, vars⟩ := (tel K).compute (hμ := large) (Shapes.base Γ.cubes Γ.topes)
  have same := Option.some.inj (e.symm.trans a.sourceRead)
  obtain ⟨_, z, _, _, hit⟩ := vars (i := 0) (A := .var 1) rfl
  have read : slot a.source 0 = some (same ▸ z) := by cases same; exact hit
  refine ⟨?_, ⟨_, read, a.images.here a.slots read⟩, fun g =>
    ⟨a.read_head g, a.read_tail g 0 read, a.testForget_map g⟩⟩
  intro eq
  exact (show redex ≠ y by decide) (congrFun eq 0)

-- Even over the same computed target and base map, the local raw
-- assignment cannot read the checked β-redex at the newest slot.
private theorem prefixLocalFailure (a : Prefix K large)
    (p : Horizontal.Points Γ a.target.1) :
    LocalBranches.assign a.target p (push a.source a.output.restricted).2
      (a.map ≫ LocalBranches.projection (push a.source a.output.restricted).2)
      (Substitution.cons redex replaceNewest) = none := by
  cases hit : LocalBranches.assign a.target p (push a.source a.output.restricted).2
      (a.map ≫ LocalBranches.projection (push a.source a.output.restricted).2)
      (Substitution.cons redex replaceNewest) with
  | none => rfl
  | some σ =>
    have images := ((LocalBranches.assign_iff (G := push a.source a.output.restricted)).mp hit).2
    have impossible := images (i := 0) (b := top a.output.restricted) rfl
    change none = some _ at impossible
    cases impossible

-- The other variable checks against the same ambient type. It fails
-- the typed face premise, since its actual slot differs on the two-color test.
private theorem wrongPrefixBoundary (large : μ.IsInaccessible) :
    Terms.Typing (L := L) K hints Γ.cubes Γ.types y (A.substTerm Γ.cubes replaceNewest) ∧
    ¬ Terms.Comparison (L := L) K hints Γ.cubes Γ.types y
      (x.substTerm Γ.cubes replaceNewest) (A.substTerm Γ.cubes replaceNewest) := by
  refine ⟨.var (i := 0) (A := .var 1) rfl, ?_⟩
  intro comparison
  let base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
  obtain ⟨G, ready, T, _, s, sy, sx⟩ := (comparison.sound (ctx := Γ.withFace left)
    (hμ := large) (base := base) (tel K) rfl rfl rfl).2
  have e : Formation.telescope (L := L) K large HorizontalEnds.H Γ.types =
      some (⟨IntervalTelescope.context K, IntervalObstruction.telescope K⟩ : Tel μ) :=
    Mounted.prefixEval (Mounted.replay K large HorizontalEnds.H)
  have actual : Formation.telescope (L := L) K large HorizontalEnds.H Γ.types = some G := ready.1
  have same := Option.some.inj (actual.symm.trans e)
  subst G
  change K.cumulativeValues.read (IntervalObstruction.telescope K) 0 =
    some (K.cumulativeValues.encode s) at sy
  change K.cumulativeValues.read (IntervalObstruction.telescope K) 1 =
    some (K.cumulativeValues.encode s) at sx
  unfold SectionValues.read at sy sx
  rw [IntervalObstruction.lookup_y K] at sy
  rw [IntervalObstruction.lookup_x K] at sx
  exact TotalGuardObstruction.older_ne_newest K
    (K.cumulativeValues.faithful ((Option.some.inj sx).trans (Option.some.inj sy).symm))

#print axioms endpointImages
#print axioms movedRestriction
#print axioms liftedRestriction
#print axioms mixedRestriction
#print axioms mixedPaste
#print axioms missingWeakenedHint
#print axioms RestrictedLift.PrefixAssignment.map
#print axioms RestrictedLift.PrefixAssignment.map_over
#print axioms RestrictedLift.PrefixAssignment.map_reindex
#print axioms RestrictedLift.PrefixAssignment.read_head
#print axioms RestrictedLift.PrefixAssignment.read_tail
#print axioms RestrictedLift.PrefixAssignment.forget
#print axioms RestrictedLift.PrefixAssignment.testForget_map
#print axioms RestrictedLift.PrefixAssignment.testBoundary
#print axioms RestrictedLift.assignCons
#print axioms assignedPrefix
#print axioms prefixReads
#print axioms prefixLocalFailure
#print axioms wrongPrefixBoundary

end
