import RzkBridge.DirectRestriction

/-!
# Checked restriction introduction with an ambient leaf

For a selected ordinal restriction, the section and its forgetting map
retain the variable's actual telescope value. The face conversion or
typed equality is interpreted at the selected face with its actual reads.
Single replacement of a restricted binder uses that leaf for the newest
slot and ordinary lookup for the preceding slots.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Restricted

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {ctx : Context} {G : Tel μ}
    {A a : Expr} {φ : Tope} {l : Level} {i : Nat} {atlas : Horizontal.Atlas μ}
    {c : Cut atlas ctx G φ} {X : RealizedTable μ μ G.1}
    {v : Section (ordinalSplit μ) (X.reindex c.i)} {s : Section (ordinalSplit μ) X}

private abbrev P := ordinalComprehension μ

/-- A section whose image under the computed inclusion is the named ambient section. -/
def Output.Leaf (o : Output G) (s : Section (ordinalSplit μ) o.ambient) :=
  {z : Section (ordinalSplit μ) o.restricted // P.mapSection o.forget z = s}

theorem Cut.var_on_face (read : slot G i = some ⟨X, s⟩) :
    slot c.F i = some ⟨X.reindex c.i, P.reindex c.i s⟩ :=
  c.slots read

/-- Factor the ambient section through the strict restriction. -/
def Cut.introduce (c : Cut atlas ctx G φ) {X : RealizedTable μ μ G.1}
    {v : Section (ordinalSplit μ) (X.reindex c.i)} {s : Section (ordinalSplit μ) X}
    (agrees : P.reindex c.i s = v) : (c.output X v).Leaf s := by
  letI := c.mono
  have e : c.i ≫ s.val = (c.trace X v).val :=
    ((P.pair_reindex c.i s).symm.trans (congrArg (fun w => (P.pair c.i X w).val) agrees))
  let q : {z : Section (ordinalSplit μ) X // c.i ≫ z.val = (c.trace X v).val} := ⟨s, e⟩
  let E := X.restrictionSections (c.trace X v) (c.reedy X v)
  exact ⟨E.symm q, congrArg Subtype.val (E.apply_symm_apply q)⟩

theorem Cut.leaf_unique (z w : (c.output X v).Leaf s) : z = w := by
  let := c.mono
  apply Subtype.ext
  apply (X.restrictionSections (c.trace X v) (c.reedy X v)).injective
  apply Subtype.ext
  exact z.property.trans w.property.symm

theorem Cut.leaf_boundary (z : (c.output X v).Leaf s) :
    P.reindex c.i s = v := by
  rw [← z.property]
  exact c.boundary X v z.val

variable {H : OrdinalHierarchy μ L.height} {hμ : μ.IsInaccessible} {hints : Hints}
    {faces : Faces atlas} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

/-- The selected reads interpret either checked face conversion or checked typed
equality. The comparison is between entries of the same pulled back display. -/
structure FaceAgreement (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) (c : Cut atlas ctx G φ) (X : RealizedTable μ μ G.1)
    (i : Nat) (a A : Expr) (w v : Section (ordinalSplit μ) (X.reindex c.i)) : Prop where
  checked : Derivable L (.convTerm (ctx.withFace φ) (.var i) a A) ∨
    Derivable L (.termEq (ctx.withFace φ) (.var i) a A)
  variableRead : run H hμ hints ctx.types c.F (.var i) = some ⟨X.reindex c.i, w⟩
  prescribedRead : boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a = some v
  equal : w = v

/-- The raw rule and its typed leaf at the actual restriction returned by the evaluator. -/
structure Introduction (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) (faces : Faces atlas) (base : CubeCtx → TopeCtx → BisimplicialSet.{u})
    (c : Cut atlas ctx G φ) (A a : Expr) (i : Nat) (X : RealizedTable μ μ G.1)
    (v : Section (ordinalSplit μ) (X.reindex c.i)) (s : Section (ordinalSplit μ) X) where
  raw : Derivable L (.hasType ctx (.var i) (.restrict A φ a))
  telescopeRead : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G
  cutRead : faces ctx G φ = some c
  ambientRead : evaluate H hμ ctx.types G A = some X
  lookup : slot G i = some ⟨X, s⟩
  buildRead : build H hμ hints faces base ctx G A φ a = some (c.output X v)
  leaf : (c.output X v).Leaf s

def introduce
    (formed : Derivable L (.isType ctx (.restrict A φ a) l))
    (ambient : Derivable L (.hasType ctx (.var i) A))
    (env : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G)
    (hit : faces ctx G φ = some c)
    (faceEnv : telescope H hμ (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (typeRead : evaluate H hμ ctx.types G A = some X)
    (lookup : slot G i = some ⟨X, s⟩)
    {w : Section (ordinalSplit μ) (X.reindex c.i)}
    (agreement : FaceAgreement H hμ hints c X i a A w v) :
    Introduction H hμ hints faces base c A a i X v s := by
  have read : run H hμ hints ctx.types c.F (.var i) =
      some ⟨X.reindex c.i, P.reindex c.i s⟩ := Cut.var_on_face (c := c) lookup
  have equal : P.reindex c.i s = w := by
    have e := Option.some.inj (read.symm.trans agreement.variableRead)
    injection e
  refine ⟨?_, env, hit, typeRead, lookup, built hit typeRead faceEnv agreement.prescribedRead,
    c.introduce (equal.trans agreement.equal)⟩
  exact agreement.checked.elim (.restrictIntro formed ambient) (.restrictIntroEq formed ambient)

variable {F : Tel μ} {δ : Context} {atlas' : Horizontal.Atlas μ}
    {d : Cut atlas' δ F φ} {τ : F.1 ⟶ G.1} {k : d.F.1 ⟶ c.F.1}

private theorem transport_leaf (o o' : Output F) (e : o = o')
    (s : Section (ordinalSplit μ) o.ambient) (z : o.Leaf s) :
    P.mapSection o'.forget (z.val.transport (congrArg Output.restricted e)) =
      s.transport (congrArg Output.ambient e) := by
  cases e
  exact z.property

/-- Pull back the very section and forgetting map returned at the source cut. -/
def Cut.reindexLeaf (face : IsPullback k d.i c.i τ)
    (z : (c.output X v).Leaf s) :
    (d.output (X.reindex τ) (c.value (X := X) (v := v) face)).Leaf (P.reindex τ s) := by
  letI := c.mono
  letI := face.mono_snd_of_mono
  let b := (c.trace X v).pull face (X.display_reindex τ)
  let hb := c.pull_reedy (X := X) (v := v) face
  let Y := X.reindex τ
  let o : Output F := ⟨Y.restriction b hb, Y, Y.restrictionForget b hb⟩
  let o' := d.output Y (c.value (X := X) (v := v) face)
  have trace : d.trace Y (c.value (X := X) (v := v) face) = b := by
    have h := c.pull_trace (X := X) (v := v) face
    change (d.trace Y (c.value (X := X) (v := v) face)).val = b.val at h
    cases a : d.trace Y (c.value (X := X) (v := v) face)
    cases e : b
    rw [a, e] at h
    cases h
    rfl
  have same : o = o' := by
    change o = ⟨Y.restriction _ _, Y, Y.restrictionForget _ _⟩
    generalize d.reedy Y (c.value (X := X) (v := v) face) = hd
    revert hd
    rw [trace]
    intro
    rfl
  let E := X.restrictionSections (c.trace X v) (c.reedy X v)
  let e := X.restriction_reindex (c.trace X v) (c.reedy X v) face hb
  let C := Y.restrictionSections b hb
  let q := E z.val
  let q' : {w : Section (ordinalSplit μ) Y // d.i ≫ w.val = b.val} :=
    ⟨P.reindex τ q.val, X.restriction_agrees_reindex (c.trace X v) face q⟩
  have preserves : (P.reindex τ z.val).transport e = C.symm q' :=
    (congrArg (fun w => (P.reindex τ w).transport e) (E.symm_apply_apply z.val).symm).trans
      (X.restrictionIntro_reindex (c.trace X v) (c.reedy X v) face hb q)
  let pulled : o.Leaf (P.reindex τ s) :=
    ⟨(P.reindex τ z.val).transport e,
      (congrArg (fun w => (C w).val) preserves).trans
        ((congrArg Subtype.val (C.apply_symm_apply q')).trans
          (congrArg (P.reindex τ) z.property))⟩
  refine ⟨(P.reindex τ z.val).transport
    (congrArg Output.restricted (c.output_reindex (d := d) face)), ?_⟩
  exact (congrArg (P.mapSection o'.forget)
    (Section.transport_trans e (congrArg Output.restricted same) (P.reindex τ z.val))).symm.trans
    (transport_leaf o o' same (P.reindex τ s) pulled)

/-- The pulled prescription is the boundary of the pulled ambient read. -/
theorem Cut.reindexLeaf_boundary (face : IsPullback k d.i c.i τ)
    (z : (c.output X v).Leaf s) :
    P.reindex d.i (P.reindex τ s) = c.value (X := X) (v := v) face :=
  d.leaf_boundary (c.reindexLeaf face z)

namespace Introduction

variable (intro : Introduction H hμ hints faces base c A a i X v s)

/-- The assignment replaces the newest restricted binder and retains the ambient telescope. -/
def singleMap : G.1 ⟶ (push G (c.output X v).restricted).1 :=
  intro.leaf.val.val

theorem singleMap_over :
    intro.singleMap ≫ (c.output X v).restricted.display.proj = 𝟙 G.1 :=
  intro.leaf.val.property

/-- Read the components of `TermSubst.single (.var i)` at their source slot types.
The newest component uses the restricted interpretation of the checked variable.
Each predecessor is an ordinary variable on the ambient telescope. -/
def singleRead : ℕ → Option (Entry μ G.1)
  | 0 => some ⟨(c.output X v).restricted, intro.leaf.val⟩
  | j + 1 =>
    run H hμ hints ctx.types G (TermSubst.single (.var i) (j + 1))

/-- Check the single replacement and compute its typed images after every generalized test. -/
theorem single
    (sc : (Expr.var i).checkScope ctx.cubes ctx.types.length = true) :
    CheckedTermSubst L (ctx.withTerm (.restrict A φ a)) ctx.types
      (TermSubst.single (.var i)) ∧
    ∀ {D : BisimplicialSet.{u}} (g : D ⟶ G.1) (j : ℕ),
      (slot (push G (c.output X v).restricted) j).map (pull (g ≫ intro.singleMap)) =
        (intro.singleRead j).map (pull g) := by
  refine ⟨CheckedTermSubst.single intro.raw sc, ?_⟩
  intro D g j
  cases j with
  | zero =>
    change some (pull (g ≫ intro.singleMap) (top (c.output X v).restricted)) =
      some (pull g ⟨(c.output X v).restricted, intro.leaf.val⟩)
    rw [pull_comp, singleMap, top_section]
  | succ j =>
    rw [slot_succ]
    change ((slot G j).map (pull (c.output X v).restricted.display.proj)).map
      (pull (g ≫ intro.singleMap)) = (slot G j).map (pull g)
    rw [Option.map_map]
    congr 1
    funext b
    change pull (g ≫ intro.singleMap) (pull (c.output X v).restricted.display.proj b) =
      pull g b
    rw [← pull_comp, Category.assoc, intro.singleMap_over, Category.comp_id]

/-- Explicit forgetting on every test computes the actual ambient variable entry. -/
theorem single_forget {D : BisimplicialSet.{u}} (g : D ⟶ G.1) :
    P.mapSection ((c.output X v).forget.reindex g) (P.reindex g intro.leaf.val) =
      P.reindex g s :=
  ((c.output X v).forget.mapSection_reindex g intro.leaf.val).symm.trans
    (congrArg (P.reindex g) intro.leaf.property)

/-- Testing the forgotten entry on the named face computes the selected boundary. -/
theorem single_boundary {D : BisimplicialSet.{u}} (g : D ⟶ c.F.1) :
    pull (g ≫ c.i) (⟨X, P.mapSection (c.output X v).forget intro.leaf.val⟩ : Entry μ G.1) =
      pull g ⟨X.reindex c.i, v⟩ := by
  rw [pull_comp]
  exact congrArg (pull g) (pack rfl (c.boundary X v intro.leaf.val))

/-- Any target leaf of the pulled ambient entry gives the same assignment
into the original extended telescope through its display pullback. -/
theorem singleMap_change (face : IsPullback k d.i c.i τ)
    (w : (d.output (X.reindex τ) (c.value (X := X) (v := v) face)).Leaf (P.reindex τ s)) :
    let e : (c.output X v).restricted.reindex τ = _ :=
      congrArg Output.restricted (c.output_reindex (d := d) (X := X) (v := v) face)
    (w.val.transport e.symm).val ≫ (P.square τ (c.output X v).restricted).map =
      τ ≫ intro.singleMap := by
  have h := d.leaf_unique w (c.reindexLeaf face intro.leaf)
  subst w
  let R := (c.output X v).restricted
  let e : R.reindex τ = _ :=
    congrArg Output.restricted (c.output_reindex (d := d) (X := X) (v := v) face)
  let z := P.reindex τ intro.leaf.val
  have h : (z.transport e).transport e.symm = z := Section.transport_trans e e.symm z
  exact (congrArg (fun b : Section (ordinalSplit μ) (R.reindex τ) =>
    b.val ≫ (P.square τ R).map) h).trans
    (P.pair_reindex τ intro.leaf.val)

/-- An ordinary image read for the same assignment would identify the
ambient table with the restricted table, even at the newest slot. -/
theorem single_images_table (slots : Slots L H ctx.types G)
    (images : Images H hμ hints (push G (c.output X v).restricted) G ctx.types
      (TermSubst.single (.var i)) intro.singleMap) :
    X = (c.output X v).restricted := by
  have e := images.here slots (i := 0) (z := top (c.output X v).restricted) rfl
  change slot G i = some (pull intro.leaf.val.val (top (c.output X v).restricted)) at e
  rw [intro.lookup, top_section] at e
  exact congrArg Sigma.fst (Option.some.inj e)

end Introduction

variable {Δ : TyCtx} {t : TermSubst} {keys : Hints}
    {faces' : Faces atlas'} {base' : CubeCtx → TopeCtx → BisimplicialSet.{u}}

/-- For a checked substitution with compatible face reads, the term in the
raw substituted judgment and the unchanged pulled leaf are aligned with the
target evaluator's restriction. The substituted term need not be a variable. -/
theorem Introduction.action
    {d : Cut atlas' (ctx.retype Δ) F φ} {k : d.F.1 ⟶ c.F.1}
    (intro : Introduction H hμ hints faces base c A a i X v s)
    (r : Rule H hμ hints faces base ctx A φ a l)
    (next : faces' (ctx.retype Δ) F φ = some d)
    (target : telescope H hμ (base' ctx.cubes (φ :: ctx.topes)) Δ = some d.F)
    (face : IsPullback k d.i c.i τ)
    (checked : CheckedTermSubst L ctx Δ t)
    (m : Moves H ctx.types Δ G F t τ)
    (n : Moves H ctx.types Δ c.F d.F t k)
    (images : Images H hμ keys c.F d.F Δ t k)
    (w : Compatible hints keys (ctx.withFace φ) Δ t atlas atlas' c.F d.F k a)
    (read : run H hμ keys Δ F ((Expr.var i).substTerm ctx.cubes t) =
      some ⟨X.reindex τ, P.reindex τ s⟩) :
    let o := d.output (X.reindex τ) (c.value (X := X) (v := v) face)
    Derivable L (.hasType (ctx.retype Δ) ((Expr.var i).substTerm ctx.cubes t)
      (.restrict (A.substTerm ctx.cubes t) φ (a.substTerm ctx.cubes t))) ∧
    build H hμ keys faces' base' (ctx.retype Δ) F (A.substTerm ctx.cubes t)
      φ (a.substTerm ctx.cubes t) = some o ∧
    run H hμ keys Δ F ((Expr.var i).substTerm ctx.cubes t) =
      some ⟨o.ambient, P.reindex τ s⟩ ∧
    ∃ z : o.Leaf (P.reindex τ s),
      z.val = (P.reindex τ intro.leaf.val).transport
        (congrArg Output.restricted (c.output_reindex (d := d) face)) := by
  obtain ⟨o, e, pulled⟩ := r.action intro.telescopeRead intro.cutRead next target face m n images w
  have eq := Option.some.inj (e.symm.trans intro.buildRead)
  subst o
  rw [c.output_reindex (d := d) face] at pulled
  exact ⟨intro.raw.substTerm checked, pulled, read, c.reindexLeaf face intro.leaf, rfl⟩

end

end RzkBridge.Direct.Restricted
