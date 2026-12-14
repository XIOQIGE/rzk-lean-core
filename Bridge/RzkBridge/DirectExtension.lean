import RzkBridge.DirectRestriction

/-!
# Explicit forgetting in a telescope extended by a horizontal restriction

A restricted variable is generic in the extended telescope. Over the
named face, its image under forgetting agrees with the weakened
prescription, including after arbitrary generalized tests.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Restricted.Extension

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {hμ : μ.IsInaccessible} {hints : Hints} {atlas : Horizontal.Atlas μ}
    {faces : Faces atlas} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    {ctx : Context} {A a : Expr} {φ : Tope} {l : Level}

abbrev weak (a : Expr) := a.renameTerm Nat.succ
abbrev extended (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) :=
  ctx.withTerm (.restrict A φ a)
abbrev castVar (A : Expr) (φ : Tope) (a : Expr) :=
  Expr.coerce (.lam (.restrict (weak A) φ (weak a)) (.var 0)) (weak A) (.var 0)

private theorem subst (Ξ : CubeCtx) (e : Expr) :
    e.substTerm Ξ (fun i => .var (i + 1)) = weak e := by
  rw [weak, ← Expr.substTerm_id (e.renameTerm Nat.succ) Ξ, Expr.substTerm_renameTerm]

theorem erase (u : Derivable L (.isType ctx A l))
    (b : Derivable L (.hasType (ctx.withFace φ) a A))
    (guard : φ.checkScope ctx.cubes = true)
    (scope : (Expr.restrict A φ a).checkScope ctx.cubes ctx.types.length = true) :
    let δ := extended ctx A φ a
    let z := castVar A φ a
    Derivable L (.hasType δ z (weak A)) ∧
      Derivable L (.convTerm (δ.withFace φ) z (weak a) (weak A)) := by
  let δ := extended ctx A φ a
  have t := Derivable.restrictForm u b
  have az : Derivable L (.isType δ (weak A) l) := by
    rw [← subst ctx.cubes]
    exact u.weakenTerm t scope
  have bz : Derivable L (.hasType (δ.withFace φ) (weak a) (weak A)) := by
    rw [← subst ctx.cubes, ← subst ctx.cubes]
    exact b.weakenTerm (t.assumeFace (φ := φ) guard) scope
  have z : Derivable L (.hasType δ (.var 0) (.restrict (weak A) φ (weak a))) :=
    .var (A := .restrict A φ a) (i := 0) (.extendContext u.checkedContext t scope) rfl
  exact ⟨.coerceApp (.restrictForget (.restrictForm az bz)) az z,
    .restrictBoundary (az.assumeFace guard) (bz.assumeFace guard) (z.assumeFace guard)
      (.assume (List.mem_cons_self ..))⟩

variable {G : Tel μ} (c : Cut atlas ctx G φ)
    (X : RealizedTable μ μ G.1) (v : Section (ordinalSplit μ) (X.reindex c.i))

private abbrev P := ordinalComprehension μ

abbrev full := push G (c.table X v)
abbrev onFace := push c.F ((c.table X v).reindex c.i)
abbrev drop := (c.table X v).display.proj
abbrev inc := (P.square c.i (c.table X v)).map
abbrev project := ((c.table X v).reindex c.i).display.proj

theorem square : inc c X v ≫ drop c X v = project c X v ≫ c.i :=
  (P.square c.i (c.table X v)).commutes

abbrev value := P.mapSection ((c.forget X v).reindex (drop c X v)) (P.generic (c.table X v))

theorem read_value : (P.pair (drop c X v) X (value c X v)).val = (c.forget X v).val := by
  unfold value
  rw [RealizedTable.Hom.pair_mapSection_reindex]
  exact (congrArg (fun m => m ≫ (c.forget X v).val)
    (P.pair_generic (c.table X v))).trans (Category.id_comp _)

/-- Any generalized point of the extension that lands on the face
computes the prescription. No section over the original base is used. -/
theorem compute {D : BisimplicialSet.{u}} (f : D ⟶ (full c X v).1) (p : D ⟶ c.F.1)
    (e : f ≫ drop c X v = p ≫ c.i) :
    f ≫ (P.pair (drop c X v) X (value c X v)).val = p ≫ (c.trace X v).val := by
  rw [read_value]
  let := c.mono
  let a := c.trace X v
  let d := X.restrictionComparison a (c.reedy X v)
  let : IsIso d := X.restrictionComparison_isIso a (c.reedy X v)
  have hd : d ≫ drop c X v = a.proj :=
    (X.restriction_pullback a (c.reedy X v)).w.trans (Category.comp_id _)
  have eq : (f ≫ inv d) ≫ a.proj = p ≫ c.i := by
    rw [← hd, Category.assoc, IsIso.inv_hom_id_assoc, e]
  change f ≫ inv d ≫ a.forget = p ≫ a.val
  rw [← Category.assoc, a.compute _ _ eq, Category.assoc, a.boundary_forget]

/-- The entry over the face extension is the weakened old boundary.
Equality of packed entries handles the two reindexing paths. -/
theorem face_entry :
    pull (inc c X v) (μ := μ) ⟨_, value c X v⟩ =
      pull (project c X v) (μ := μ) ⟨_, v⟩ := by
  let i := inc c X v
  let j := drop c X v
  let p := project c X v
  let a := value c X v
  have left := P.pair_precomp j i X a
  have right := P.pair_precomp c.i p X v
  have h := left.symm.trans ((compute c X v i p (square c X v)).trans right)
  have lemma' {D : BisimplicialSet.{u}} {f g : D ⟶ G.1}
      {s : Section (ordinalSplit μ) (X.reindex f)}
      {t : Section (ordinalSplit μ) (X.reindex g)}
      (e : f = g) (w : (P.pair f X s).val = (P.pair g X t).val) :
      (⟨_, s⟩ : Entry μ D) = ⟨_, t⟩ := by
    subst g
    have eq := congrArg (P.unpair f X) (Subtype.ext w)
    rw [P.unpair_pair, P.unpair_pair] at eq
    rw [eq]
  exact (pack (X.reindex_comp j i).symm (a := P.reindex i a) rfl).trans
    ((lemma' (square c X v) h).trans (pack (X.reindex_comp c.i p).symm
      (a := P.reindex p v) rfl).symm)

structure Chart (c : Cut atlas ctx G φ) (X : RealizedTable μ μ G.1)
    (v : Section (ordinalSplit μ) (X.reindex c.i)) where
  F : Tel μ
  f : F.1 ⟶ (full c X v).1
  topSlot : slot F 0 = some (pull f (top (c.table X v)))
  face : Option {p : F.1 ⟶ c.F.1 // f ≫ drop c X v = p ≫ c.i}

def original : Chart c X v where
  F := full c X v
  f := 𝟙 _
  topSlot := by rw [pull_id]; rfl
  face := none

def limited : Chart c X v where
  F := onFace c X v
  f := inc c X v
  topSlot := by rw [show inc c X v = (P.square c.i (c.table X v)).map from rfl, top_square]; rfl
  face := some ⟨project c X v, square c X v⟩

namespace Chart

variable {c X v} (s : Chart c X v)

abbrev ambient := (X.reindex (drop c X v)).reindex s.f
abbrev restricted := ((c.table X v).reindex (drop c X v)).reindex s.f
abbrev forget := ((c.forget X v).reindex (drop c X v)).reindex s.f

def type (A a : Expr) (e : Expr) : Option (RealizedTable μ μ s.F.1) :=
  if e = weak (.restrict A φ a) then some s.restricted
  else if e = weak A then some s.ambient else none

def hom (A a : Expr) (S T : RealizedTable μ μ s.F.1) (e : Expr) : Option (RealizedTable.Hom S T) :=
  if e = .lam (weak (.restrict A φ a)) (.var 0) then checkHom S T s.forget else none

def apply (A a : Expr) (T : RealizedTable μ μ s.F.1) (e : Expr) :
    Option (Section (ordinalSplit μ) T) := do
  let z ← slot s.F 0
  let m ← s.hom A a z.1 T e
  pure (P.mapSection m z.2)

variable (H hμ hints)

def prescribed (a : Expr) (T : RealizedTable μ μ s.F.1) : Option (Section (ordinalSplit μ) T) := do
  let p ← s.face
  let z ← boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a
  check T (pull p.val ⟨_, z⟩)

def term (A a : Expr) (T : RealizedTable μ μ s.F.1) (e : Expr) :
    Option (Section (ordinalSplit μ) T) :=
  if e = castVar A φ a then s.apply A a T (.lam (weak (.restrict A φ a)) (.var 0))
  else if e = weak a then s.prescribed H hμ hints a T else none

def ops (A a : Expr) : LocalOps s.F := ⟨s.type A a, s.term H hμ hints A a, s.hom A a⟩

end Chart

namespace Chart

variable {c X v} (s : Chart c X v)

theorem read_type (A a : Expr) : s.type A a (weak A) = some s.ambient := by
  have ne : weak A ≠ weak (.restrict A φ a) := by
    intro e
    have h := congrArg sizeOf e
    change sizeOf (weak A) = sizeOf (Expr.restrict (weak A) φ (weak a)) at h
    simp only [Expr.restrict.sizeOf_spec] at h
    omega
  exact (ite_eq_right ne).trans (ite_eq_left rfl)

theorem read_cast (A a : Expr) :
    s.term H hμ hints A a s.ambient (castVar A φ a) = some (P.reindex s.f (value c X v)) := by
  rw [term, ite_eq_left rfl, apply, s.topSlot]
  have h : s.hom A a s.restricted s.ambient (.lam (weak (.restrict A φ a)) (.var 0)) =
      some s.forget := by rw [hom, ite_eq_left rfl, checkHom_ok]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  erw [h, Option.bind_some]
  exact congrArg some (((c.forget X v).reindex (drop c X v)).mapSection_reindex _ _).symm

end Chart

private theorem not_cast : weak a ≠ castVar A φ a := by
  cases a <;> simp [weak, castVar, Expr.renameTerm]
  rename_i _ _ z
  cases z <;> simp [Expr.renameTerm]

variable (H hμ hints)

def program (A a : Expr) : Program μ := fun δ =>
  if δ = extended ctx A φ a then
    some ⟨_, (original c X v).ops H hμ hints A a⟩
  else if δ = (extended ctx A φ a).withFace φ then
    some ⟨_, (limited c X v).ops H hμ hints A a⟩
  else none

variable {H hμ hints c X v}

theorem selected (u : CheckedContext L (extended ctx A φ a))
    (g : CheckedContext L ((extended ctx A φ a).withFace φ))
    (depth : G.2.depth = ctx.types.length) (depth' : c.F.2.depth = ctx.types.length) :
    let Q := program H hμ hints c X v A a
    Selected L Q (extended ctx A φ a) ((original c X v).ops H hμ hints A a) ∧
    Selected L Q ((extended ctx A φ a).withFace φ) ((limited c X v).ops H hμ hints A a) := by
  have e : (extended ctx A φ a).withFace φ ≠ extended ctx A φ a := by
    intro h
    have eq := congrArg (fun δ : Context => δ.topes.length) h
    change (φ :: ctx.topes).length = ctx.topes.length at eq
    simp at eq
  refine ⟨⟨by simp [program], u, ?_⟩, ⟨by simp [program, e], g, ?_⟩⟩
  · exact congrArg Nat.succ depth
  · exact congrArg Nat.succ depth'

private theorem read_slot {i : ℕ}
    (b : boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) (.var i) = some v) :
    slot c.F i = some ⟨_, v⟩ := by
  change (slot c.F i).bind (check (X.reindex c.i)) = some v at b
  obtain ⟨⟨T, z⟩, hit, e⟩ := Option.bind_eq_some_iff.mp b
  unfold check at e
  split at e
  · rename_i eq
    change T = _ at eq
    subst T
    have eq : z = v := Option.some.inj e
    subst z
    exact hit
  · cases e

private theorem weakened (b : boundary H hμ hints atlas (ctx.withFace φ) c.F
    (X.reindex c.i) a = some v) :
    (limited c X v).term H hμ hints A a (limited c X v).ambient (weak a) =
      some (P.reindex (inc c X v) (value c X v)) := by
  rw [Chart.term, ite_eq_right not_cast, ite_eq_left rfl, Chart.prescribed]
  simp only [limited, b, Option.bind_eq_bind, Option.bind_some]
  erw [← face_entry c X v]
  exact check_ok _

theorem boundary_valid
    (b : boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a = some v)
    (h : Selected L (program H hμ hints c X v A a) ((extended ctx A φ a).withFace φ)
      ((limited c X v).ops H hμ hints A a)) :
    (interpret L H (program H hμ hints c X v A a)).Valid
      (.convTerm ((extended ctx A φ a).withFace φ) (castVar A φ a) (weak a) (weak A)) := by
  let s := limited c X v
  let y := P.reindex (inc c X v) (value c X v)
  refine ⟨s.F, h.ready, s.ambient, (h.type (H := H) _).trans (s.read_type A a),
    y, h.denotes y (by trivial) (s.read_cast _ _), ?_⟩
  by_cases n : NonVar (weak a)
  · exact h.denotes _ n (weakened b)
  cases a <;> try exact (n trivial).elim
  case var i =>
    have z : slot (onFace c X v) (i + 1) = some (pull (inc c X v) ⟨_, value c X v⟩) := by
      rw [face_entry]
      unfold onFace
      rw [slot_succ, read_slot b, Option.map_some]
    change H.cumulativeValues.read (onFace c X v).2 (i + 1) =
      some (H.cumulativeValues.encode (P.reindex (inc c X v) (value c X v)))
    exact congrArg (Option.map (fun t : Entry μ (onFace c X v).1 =>
      H.cumulativeValues.encode t.2)) z

/-- The semantic input and the coercion itself use the chart's
actual lookup and the reindexed forgetful morphism. -/
theorem premises {δ : Context} {Q : Program μ} {s : Chart c X v}
    (h : Selected L Q δ (s.ops H hμ hints A a)) :
    let J := interpret L H Q
    let R := weak (.restrict A φ a)
    J.Valid (.hasType δ (.var 0) R) ∧ J.Valid (.subType δ R (weak A) (.lam R (.var 0))) := by
  have t : (s.ops H hμ hints A a).ty (weak (.restrict A φ a)) = some s.restricted := by
    change s.type A a _ = _
    rw [Chart.type, ite_eq_left rfl]
  refine ⟨h.var (P.reindex s.f (P.generic (c.table X v))) t s.topSlot,
    h.subtype s.forget t (s.read_type A a) ?_⟩
  change s.hom A a _ _ _ = _
  rw [Chart.hom, ite_eq_left rfl, checkHom_ok]

/-- The constrained table and the boundary entry are both computed
before extending the telescope. The two judgments use one program. -/
theorem sound (r : Rule H hμ hints faces base ctx A φ a l)
    (scope : (Expr.restrict A φ a).checkScope ctx.cubes ctx.types.length = true) :
    let δ := extended ctx A φ a
    let t := Judgment.hasType δ (castVar A φ a) (weak A)
    let b := Judgment.convTerm (δ.withFace φ) (castVar A φ a) (weak a) (weak A)
    ∃ (G : Tel μ) (c : Cut atlas ctx G φ) (X : RealizedTable μ μ G.1)
        (v : Section (ordinalSplit μ) (X.reindex c.i)),
      telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G ∧
      faces ctx G φ = some c ∧
      build H hμ hints faces base ctx G A φ a = some (c.output X v) ∧
      boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a = some v ∧
      let J := interpret L H (program H hμ hints c X v A a)
      let R := weak (.restrict A φ a)
      (Derivable L t ∧ J.Valid t) ∧ (Derivable L b ∧ J.Valid b) ∧
      J.Valid (.hasType δ (.var 0) R) ∧ J.Valid (.subType δ R (weak A) (.lam R (.var 0))) := by
  obtain ⟨G, ok, _, _⟩ := r.tel.ready (hμ := hμ) (base := base) r.scope
  obtain ⟨_, c, X, v, _, hit, _, _, result, e, x, y, _⟩ := r.compute ok.1
  have guard : (ctx.withFace φ).topes.all (Tope.checkScope ctx.cubes) = true := by
    change (φ :: ctx.topes).all _ = true
    simp [r.guard, r.scope]
  obtain ⟨F, f, depth, _, _⟩ := r.tel.compute (hμ := hμ) (base ctx.cubes (φ :: ctx.topes))
  have eq := Option.some.inj (f.symm.trans e)
  subst F
  have raw := (r.prescribed.compute (faces := faces) r.tel guard e x).1
  obtain ⟨left, right⟩ := erase (r.form.erase ok.2.1 rfl) raw r.guard scope
  obtain ⟨full, face⟩ := selected (H := H) (hμ := hμ) (hints := hints)
    (c := c) (X := X) (v := v) (A := A) (a := a)
    left.checkedContext right.checkedContext ok.2.2 depth
  exact ⟨G, c, X, v, ok.1, hit, result, y,
    ⟨left, full.typed _ ((original c X v).read_type A a)
      (by trivial) ((original c X v).read_cast _ _)⟩, ⟨right, boundary_valid y face⟩, premises full⟩

/-- A further test of the chart value agrees with evaluation by
pullback along the composite. -/
theorem cast_natural (c : Cut atlas ctx G φ) (X : RealizedTable μ μ G.1)
    (v : Section (ordinalSplit μ) (X.reindex c.i)) (s : Chart c X v)
    {D : BisimplicialSet.{u}} (g : D ⟶ s.F.1) :
    pull g (μ := μ) ⟨s.ambient, P.reindex s.f (value c X v)⟩ =
      pull (g ≫ s.f) ⟨_, value c X v⟩ :=
  (pull_comp (μ := μ) s.f g ⟨_, value c X v⟩).symm

end
end RzkBridge.Direct.Restricted.Extension
