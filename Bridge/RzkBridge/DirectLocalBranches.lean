import RzkCore.CheckedSubstitutionInterchange
import RzkBridge.DirectSoundness

/-!
# Local branches of a horizontal disjunction

Each branch supplies a lift on its own piece. Descent checks agreement
on the actual pullback, so the branches need no global sections.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches

open Horizontal

universe u
noncomputable section
variable {μ : Cardinal.{u}} {B C D E : BisimplicialSet.{u}}
    {X : RealizedTable μ μ B} {σ : C ⟶ B}

abbrev Value (X : RealizedTable μ μ B) (σ : C ⟶ B) :=
  ArrowOver (ordinalSplit μ) σ X

theorem over (a : Value X σ) : a.val ≫ X.display.proj = σ := a.property

attribute [local instance] Cover.left Cover.right

variable (c : Cover C) (a : Value X (c.i ≫ σ)) (b : Value X (c.j ≫ σ))

def Match : Prop := c.l ≫ a.val = c.r ≫ b.val

def descend (h : Match c a b) : Value X σ := by
  let z := (c.covers.isPushout c.meet).desc _ _ (show c.l ≫ a.val = c.r ≫ b.val from h)
  refine ⟨z, ?_⟩
  change z ≫ X.display.proj = σ
  apply (c.covers.isPushout c.meet).hom_ext
  · rw [← Category.assoc, show c.i ≫ z = a.val from
      (c.covers.isPushout c.meet).inl_desc _ _ h, over]
  · rw [← Category.assoc, show c.j ≫ z = b.val from
      (c.covers.isPushout c.meet).inr_desc _ _ h, over]

theorem left (h : Match c a b) : c.i ≫ (descend c a b h).val = a.val :=
  (c.covers.isPushout c.meet).inl_desc _ _ h

theorem right (h : Match c a b) : c.j ≫ (descend c a b h).val = b.val :=
  (c.covers.isPushout c.meet).inr_desc _ _ h

theorem unique (h : Match c a b) (z : Value X σ)
    (u : c.i ≫ z.val = a.val) (v : c.j ≫ z.val = b.val) :
    z = descend c a b h :=
  Subtype.ext ((c.covers.isPushout c.meet).hom_ext (u.trans (left c a b h).symm)
    (v.trans (right c a b h).symm))

def paste : Option (Value X σ) := by
  classical
  exact if h : Match c a b then some (descend c a b h) else none

theorem reject (h : ¬ Match c a b) : paste c a b = none := dite_eq_right h

theorem accept (h : Match c a b) : paste c a b = some (descend c a b h) := dite_eq_left h

variable {c} {d : Cover D} {τ : D ⟶ C} {a b}

def restrict (a : Value X σ) (τ : D ⟶ C) : Value X (τ ≫ σ) :=
  ⟨τ ≫ a.val, by
    change (τ ≫ a.val) ≫ X.display.proj = _
    rw [Category.assoc, over]⟩

variable (m : Horizontal.Change c d τ)
    {u : Value X (d.i ≫ τ ≫ σ)} {v : Value X (d.j ≫ τ ≫ σ)}

/-- The same two values restricted to new pieces. Their compatibility
is a consequence of the old overlap, with no new equality premise. -/
theorem change (h : Match c a b) (l : u.val = m.f ≫ a.val) (r : v.val = m.g ≫ b.val) :
    Match d u v := by
  have e : c.l ≫ a.val = c.r ≫ b.val := h
  change d.l ≫ u.val = d.r ≫ v.val
  rw [l, r, ← Category.assoc, ← Category.assoc]
  have fst : Cover.toMeet m ≫ c.l = d.l ≫ m.f := c.meet.lift_fst _ _ _
  have snd : Cover.toMeet m ≫ c.r = d.r ≫ m.g := c.meet.lift_snd _ _ _
  rw [← fst, ← snd, Category.assoc, Category.assoc, e]

theorem natural (h : Match c a b) (l : u.val = m.f ≫ a.val) (r : v.val = m.g ≫ b.val) :
    paste d u v = some (restrict (descend c a b h) τ) := by
  rw [accept d u v (change m h l r)]
  apply congrArg some
  symm
  apply unique
  · change d.i ≫ τ ≫ _ = _
    rw [← Category.assoc, ← m.leftExact.w, Category.assoc, left, l]
  · change d.j ≫ τ ≫ _ = _
    rw [← Category.assoc, ← m.rightExact.w, Category.assoc, right, r]

section Comparison
open CategoryTheory.Limits

variable {U V : BisimplicialSet.{u}} {i : U ⟶ C} {j : V ⟶ D}
  [Mono i] [Mono j] {γ : Context} {p : Points γ C} {φ : Tope}

/-- Two independent presentations of the same named guard on related
tests are automatically cartesian. -/
theorem namedSquare (s : Names p φ i) (t : Names (p.pull τ) φ j) :
    ∃ f, IsPullback f j i τ := by
  let h : ∀ m n, IsIso (((pullback.snd i (j ≫ τ)).app m).app n) := by
    intro m n
    apply (isIso_iff_bijective _).mpr
    refine ⟨injective_of_mono _, ?_⟩
    intro x
    have hit : Nonempty (Fiber i (((τ.app m).app n) (((j.app m).app n) x))) :=
      (s _).mpr ((t _).mp ⟨⟨x, rfl⟩⟩)
    obtain ⟨z⟩ := hit
    obtain ⟨y, _, e⟩ := Types.exists_of_isPullback
      (((IsPullback.of_hasPullback i (j ≫ τ)).app m).app n) z.val x z.property
    exact ⟨y, e⟩
  let : ∀ m, IsIso ((pullback.snd i (j ≫ τ)).app m) := fun m => NatIso.isIso_of_isIso_app _
  let : IsIso (pullback.snd i (j ≫ τ)) := NatIso.isIso_of_isIso_app _
  let f := inv (pullback.snd i (j ≫ τ)) ≫ pullback.fst i (j ≫ τ)
  have comm : f ≫ i = j ≫ τ := by
    unfold f
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨f, IsPullback.of_forall_isPullback_app fun m =>
    IsPullback.of_forall_isPullback_app fun n =>
      (Types.isPullback_iff _ _ _ _).mpr ⟨congr_app (congr_app comm m) n, ?_, ?_⟩⟩
  · rintro x y ⟨_, e⟩
    exact injective_of_mono ((j.app m).app n) e
  · intro x y e
    have a : Nonempty (Fiber j y) := (t y).mpr ((s _).mp ⟨⟨x, e⟩⟩)
    obtain ⟨z, rfl⟩ := a.some
    refine ⟨z, ?_, rfl⟩
    apply injective_of_mono ((i.app m).app n)
    exact (ConcreteCategory.congr_hom (congr_app (congr_app comm m) n) z).trans e.symm

end Comparison

section Guards
variable {γ : Context} (p : Points γ B) (σ : C ⟶ B) (φ ψ : Tope)

def Geometry (c : Cover C) : Prop :=
  Names (p.pull σ) φ c.i ∧ Names (p.pull σ) ψ c.j

def find : Option (Cover C) := by
  classical
  exact if h : ∃ c, Geometry p σ φ ψ c then some h.choose else none

variable {p σ φ ψ}

theorem found (e : find p σ φ ψ = some c) : Geometry p σ φ ψ c := by
  unfold find at e
  split at e
  · rename_i h
    cases e
    exact h.choose_spec
  · cases e

theorem choose (g : Geometry p σ φ ψ c) : ∃ d, find p σ φ ψ = some d := by
  have ex : ∃ d, Geometry p σ φ ψ d := ⟨c, g⟩
  exact ⟨ex.choose, dite_eq_left ex⟩

theorem alongside (g : Geometry p σ φ ψ c) (τ : D ⟶ C) :
    ∃ d, find p (τ ≫ σ) φ ψ = some d ∧ Nonempty (Horizontal.Change c d τ) := by
  let m := Cover.comparison c τ
  have q : Geometry p (τ ≫ σ) φ ψ (c.pullbackCover τ) :=
    ⟨g.1.pull m.leftExact, g.2.pull m.rightExact⟩
  obtain ⟨d, e⟩ := choose q
  obtain ⟨u, l⟩ := namedSquare (τ := τ) g.1 (found e).1
  obtain ⟨v, r⟩ := namedSquare (τ := τ) g.2 (found e).2
  exact ⟨d, e, ⟨⟨u, v, l, r⟩⟩⟩

end Guards

section Read
open Substitution
variable {γ : Context} (G : Tel μ) (T : RealizedTable μ μ G.1) (p : Points γ G.1)

def read {C : BisimplicialSet.{u}} (σ : C ⟶ G.1) : Expr → Option (Value T σ)
  | .var i => ((slot G i).bind (check T)).map fun a =>
      ⟨σ ≫ a.val, by
        have e : a.val ≫ T.display.proj = 𝟙 G.1 := a.property
        change (σ ≫ a.val) ≫ T.display.proj = _
        rw [Category.assoc, e, Category.comp_id]⟩
  | .recOr φ x ψ y =>
    (find p σ φ ψ).bind fun d =>
      (read (d.i ≫ σ) x).bind fun u =>
        (read (d.j ≫ σ) y).bind fun v => paste d u v
  | _ => none

variable {G T p} {e : Expr} {σ : C ⟶ G.1} {ζ : D ⟶ G.1}

theorem map_read {z : Value T σ} (h : read G T p σ e = some z)
    (f : D ⟶ C) (eq : f ≫ σ = ζ) :
    ∃ w, read G T p ζ e = some w ∧ w.val = f ≫ z.val := by
  induction e generalizing C D with
  | var i =>
    subst ζ
    rw [read] at h ⊢
    obtain ⟨x, u, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [u]
    exact ⟨_, rfl, Category.assoc _ _ _⟩
  | recOr φ x ψ y ix iy =>
    rw [read] at h ⊢
    obtain ⟨c, hc, t⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨b, hb, t⟩ := Option.bind_eq_some_iff.mp t
    by_cases k : Match c a b
    · rw [accept c a b k] at t
      cases t
      subst ζ
      obtain ⟨d, hd, ⟨m⟩⟩ := alongside (found hc) f
      obtain ⟨u, hu, l⟩ := ix ha m.f (by rw [← Category.assoc, m.leftExact.w, Category.assoc])
      obtain ⟨v, hv, r⟩ := iy hb m.g (by rw [← Category.assoc, m.rightExact.w, Category.assoc])
      rw [hd, Option.bind_some, hu, Option.bind_some, hv, Option.bind_some]
      exact ⟨_, natural m k l r, rfl⟩
    · rw [reject c a b k] at t
      cases t
  | _ => simp only [read, reduceCtorEq] at h
end Read

section Local

open Substitution
variable {γ : Context} {G : Tel μ} {T : RealizedTable μ μ G.1}
    {p : Points γ G.1} {σ : C ⟶ G.1} {x y : Expr}

variable {φ ψ : Tope} {z : Value T σ}

theorem restrict_read {e : Expr} (h : read G T p σ e = some z) (f : D ⟶ C) :
    read G T p (f ≫ σ) e = some (restrict z f) := by
  obtain ⟨w, hw, eq⟩ := map_read h f rfl
  exact hw.trans (congrArg some (Subtype.ext eq))

theorem components (h : read G T p σ (.recOr φ x ψ y) = some z)
    (hit : find p σ φ ψ = some c) :
    read G T p (c.i ≫ σ) x = some (restrict z c.i) ∧
    read G T p (c.j ≫ σ) y = some (restrict z c.j) := by
  rw [read, hit, Option.bind_some] at h
  obtain ⟨a, l, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, r, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases k : Match c a b
  · rw [accept c a b k] at h
    cases h
    exact ⟨l.trans (congrArg some (Subtype.ext (left c a b k).symm)),
      r.trans (congrArg some (Subtype.ext (right c a b k).symm))⟩
  · rw [reject c a b k] at h
    cases h

private theorem further {E : BisimplicialSet.{u}} {a : E ⟶ C} {b : D ⟶ C}
    {e : Expr} (h : read G T p (a ≫ σ) e = some (restrict z a))
    (f : D ⟶ E) (w : f ≫ a = b) :
    read G T p (b ≫ σ) e = some (restrict z b) := by
  obtain ⟨t, ht, eq⟩ := map_read h f (ζ := b ≫ σ) (by rw [← Category.assoc, w])
  refine ht.trans (congrArg some (Subtype.ext ?_))
  change t.val = b ≫ z.val
  rw [eq, show (restrict z a).val = a ≫ z.val from rfl, ← Category.assoc, w]

/-- Compute on any named piece, regardless of the cover chosen by find. -/
theorem split_named (h : read G T p σ (.recOr φ x ψ y) = some z)
    (g : Geometry p σ φ ψ c) :
    read G T p (c.i ≫ σ) x = some (restrict z c.i) ∧
    read G T p (c.j ≫ σ) y = some (restrict z c.j) := by
  obtain ⟨d, hit⟩ := choose g
  obtain ⟨a, b⟩ := components h hit
  let := c.left
  let := c.right
  let := d.left
  let := d.right
  obtain ⟨l, i⟩ := namedSquare (τ := 𝟙 C) (found hit).1 g.1
  obtain ⟨r, j⟩ := namedSquare (τ := 𝟙 C) (found hit).2 g.2
  exact ⟨further a l (i.w.trans (Category.comp_id _)),
    further b r (j.w.trans (Category.comp_id _))⟩

private theorem full {U : BisimplicialSet.{u}} {i : U ⟶ C} [Mono i]
    {e : Expr} (h : read G T p (i ≫ σ) e = some (restrict z i))
    (piece : Names (p.pull σ) φ i) (all : Names (p.pull σ) φ (𝟙 C)) :
    read G T p σ e = some z := by
  obtain ⟨u, hu⟩ := namedSquare (τ := 𝟙 C) piece all
  have w : u ≫ i = 𝟙 C := hu.w.trans (Category.comp_id _)
  obtain ⟨t, ht, eq⟩ := map_read h u (ζ := σ) (by rw [← Category.assoc, w, Category.id_comp])
  refine ht.trans (congrArg some (Subtype.ext ?_))
  rw [eq, show (restrict z i).val = i ≫ z.val from rfl, ← Category.assoc, w, Category.id_comp]

private theorem covered (h : read G T p σ (.recOr φ x ψ y) = some z) :
    ∃ c, find p σ φ ψ = some c := by
  cases hit : find p σ φ ψ with
  | none => simp [read, hit] at h
  | some c => exact ⟨_, rfl⟩

theorem betaLeft (h : read G T p σ (.recOr φ x ψ y) = some z)
    (all : Names (p.pull σ) φ (𝟙 C)) : read G T p σ x = some z := by
  obtain ⟨c, hit⟩ := covered h
  let := c.left
  exact full (components h hit).1 (found hit).1 all

theorem betaRight (h : read G T p σ (.recOr φ x ψ y) = some z)
    (all : Names (p.pull σ) ψ (𝟙 C)) : read G T p σ y = some z := by
  obtain ⟨c, hit⟩ := covered h
  let := c.right
  exact full (components h hit).2 (found hit).2 all

/-- Either side may compute using guards that hold throughout this test. -/
inductive OverlapAgreement (p : Points γ C) : Expr → Expr → Prop where
  | refl (x : Expr) : OverlapAgreement p x x
  | empty {x y : Expr} : (∀ m n, IsEmpty ((C.obj m).obj n)) → OverlapAgreement p x y
  | symm {x y : Expr} : OverlapAgreement p x y → OverlapAgreement p y x
  | left {φ ψ : Tope} {x y t : Expr} : Names p φ (𝟙 C) → OverlapAgreement p x t →
      OverlapAgreement p (.recOr φ x ψ y) t
  | right {φ ψ : Tope} {x y t : Expr} : Names p ψ (𝟙 C) → OverlapAgreement p y t →
      OverlapAgreement p (.recOr φ x ψ y) t

theorem OverlapAgreement.equal {w : Value T σ} (d : OverlapAgreement (p.pull σ) x y)
    (a : read G T p σ x = some z) (b : read G T p σ y = some w) : z = w := by
  induction d generalizing z w with
  | refl => exact Option.some.inj (a.symm.trans b)
  | empty e =>
    apply Subtype.ext
    ext m n t
    exact ((e m n).false t).elim
  | symm _ ih => exact (ih b a).symm
  | left e _ ih => exact ih (betaLeft a e) b
  | right e _ ih => exact ih (betaRight a e) b

theorem compatible {a : Value T (c.i ≫ σ)} {b : Value T (c.j ≫ σ)}
    (e : read G T p (c.i ≫ σ) x = some a)
    (f : read G T p (c.j ≫ σ) y = some b)
    (d : OverlapAgreement (p.pull ((c.r ≫ c.j) ≫ σ)) x y) : Match c a b := by
  obtain ⟨u, g, r⟩ := map_read e c.l (ζ := (c.r ≫ c.j) ≫ σ)
    (by rw [← Category.assoc, c.meet.w])
  obtain ⟨v, k, s⟩ := map_read f c.r (ζ := (c.r ≫ c.j) ≫ σ) (Category.assoc _ _ _).symm
  exact r.symm.trans ((congrArg Subtype.val (d.equal g k)).trans s)

end Local

section Conversion
open Substitution
variable {γ : Context} {G : Tel μ} {T : RealizedTable μ μ G.1}
    {p : Points γ G.1} {σ : C ⟶ G.1} {φ ψ : Tope} {x y : Expr}

/-- A conversion certificate for branches whose overlap calculation
uses only reflexivity, contradiction or a selected disjunction leg. -/
inductive LocalConversion (L : UniverseLimits) (δ : Context) (A : Expr) :
    Expr → Expr → Prop where
  | refl {x : Expr} : Derivable L (.hasType δ x A) → LocalConversion L δ A x x
  | absurd {x y : Expr} : Derivable L (.hasType δ x A) → Derivable L (.hasType δ y A) →
      TopeEntails δ.cubes δ.topes .bot → LocalConversion L δ A x y
  | left {φ ψ : Tope} {x y : Expr} :
      Derivable L (.hasType δ (.recOr φ x ψ y) A) →
      Derivable L (.hasType (δ.withFace φ) x A) →
      TopeEntails δ.cubes δ.topes φ → LocalConversion L δ A (.recOr φ x ψ y) x
  | right {φ ψ : Tope} {x y : Expr} :
      Derivable L (.hasType δ (.recOr φ x ψ y) A) →
      Derivable L (.hasType (δ.withFace ψ) y A) →
      TopeEntails δ.cubes δ.topes ψ → LocalConversion L δ A (.recOr φ x ψ y) y

variable {L : UniverseLimits} {δ : Context} {A : Expr}

theorem LocalConversion.raw (d : LocalConversion L δ A x y) :
    Derivable L (.convTerm δ x y A) := by
  cases d with
  | refl t => exact .termRefl t
  | absurd a b e => exact .termEqOfBot a b e
  | left t a e => exact .recOrBetaLeft t a e
  | right t b e => exact .recOrBetaRight t b e

/-- Every cell respects the current stack of face assumptions. -/
def Supports (p : Points γ C) (Φ : TopeCtx) : Prop :=
  ∀ ⦃m n : Degree⦄ (w : (C.obj m).obj n),
    ShapeContexts.satisfies horizontalInterval (p.row w) Φ

variable {Φ : TopeCtx}

theorem atIdentity {p : Points γ C} (h : Supports p Φ)
    (d : TopeEntails γ.cubes Φ φ) : Names p φ (𝟙 C) :=
  fun _ _ w => ⟨fun _ => ShapeContexts.entails_sound horizontalInterval d (p.row w) (h w),
    fun _ => ⟨⟨w, rfl⟩⟩⟩

theorem LocalConversion.agree {p : Points γ C}
    (d : LocalConversion L δ A x y) (cube : δ.cubes = γ.cubes) (h : Supports p δ.topes) :
    OverlapAgreement p x y := by
  cases d with
  | refl => exact .refl _
  | absurd _ _ e =>
    rw [cube] at e
    exact .empty fun _ _ => ⟨fun w =>
      ShapeContexts.entails_sound horizontalInterval e (p.row w) (h w)⟩
  | left _ _ e => rw [cube] at e; exact .left (atIdentity h e) (.refl _)
  | right _ _ e => rw [cube] at e; exact .right (atIdentity h e) (.refl _)

theorem Supports.meet (h : Supports (p.pull σ) Φ) (g : Geometry p σ φ ψ c) :
    Supports (p.pull ((c.r ≫ c.j) ≫ σ)) (ψ :: φ :: Φ) := by
  intro m n w χ hc
  let t := ((c.j.app m).app n) (((c.r.app m).app n) w)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (g.2 t).mp ⟨⟨_, rfl⟩⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (g.1 t).mp ⟨⟨((c.l.app m).app n) w,
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app c.meet.w m) n) w⟩⟩
  · exact h t _ hc

theorem Supports.face {p : Points γ C} (h : Supports p Φ)
    (n : Names p φ (𝟙 C)) : Supports p (φ :: Φ) := by
  intro m k w χ e
  rcases List.mem_cons.mp e with rfl | f
  · exact (n w).mp ⟨⟨w, rfl⟩⟩
  · exact h w _ f

section
variable (G T p L A)

/-- Typed equality on a test. Transitivity checks that its middle term
can actually be read there. A face split needs a named geometric cover. -/
inductive Equality : {C : BisimplicialSet.{u}} → (C ⟶ G.1) → Context → Expr → Expr → Prop where
  | step {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context} {x y : Expr} :
      Derivable L (.hasType δ x A) → Derivable L (.hasType δ y A) →
      LocalConversion L δ A x y → Equality σ δ x y
  | symm {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context} {x y : Expr} :
      Equality σ δ x y → Equality σ δ y x
  | trans {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context} {x y z : Expr} :
      Equality σ δ x y → Equality σ δ y z →
      (read G T p σ y).isSome = true → Equality σ δ x z
  | cover {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context} {x y : Expr}
      {φ ψ : Tope} {c : Cover C} :
      Derivable L (.hasType δ x A) → Derivable L (.hasType δ y A) →
      Geometry p σ φ ψ c →
      Equality (c.i ≫ σ) (δ.withFace φ) x y →
      Equality (c.j ≫ σ) (δ.withFace ψ) x y →
      TopeEntails δ.cubes δ.topes (.disj φ ψ) → Equality σ δ x y
end

theorem Equality.raw (d : Equality G T p L A σ δ x y) :
    Derivable L (.termEq δ x y A) := by
  induction d with
  | step a b e => exact .termEqStep a b e.raw
  | symm _ i => exact .termSymm i
  | trans _ _ _ i j => exact .termTrans i j
  | cover a b _ _ _ e i j => exact .termCover a b i j e

theorem Supports.piece {Φ : TopeCtx} {D : BisimplicialSet.{u}} {φ : Tope} {i : D ⟶ C}
    (h : Supports (p.pull σ) Φ) (n : Names (p.pull σ) φ i) :
    Supports (p.pull (i ≫ σ)) (φ :: Φ) := by
  intro m k w χ e
  let t := ((i.app m).app k) w
  rcases List.mem_cons.mp e with rfl | f
  · exact (n t).mp ⟨⟨w, rfl⟩⟩
  · exact h t _ f

theorem Equality.equal {v w : Value T σ} (d : Equality G T p L A σ δ x y)
    (cube : δ.cubes = γ.cubes) (h : Supports (p.pull σ) δ.topes)
    (a : read G T p σ x = some v) (b : read G T p σ y = some w) : v = w := by
  induction d with
  | step _ _ e => exact (e.agree cube h).equal a b
  | symm _ ih => exact (ih cube h b a).symm
  | trans _ _ mid i j =>
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.mp mid
    exact (i cube h a e).trans (j cube h e b)
  | @cover C σ δ x y φ ψ c _ _ g _ _ _ i j =>
    let := c.left
    let := c.right
    apply Subtype.ext
    apply (c.covers.isPushout c.meet).hom_ext
    · exact congrArg Subtype.val
        (i cube (h.piece g.1) (restrict_read a c.i) (restrict_read b c.i))
    · exact congrArg Subtype.val
        (j cube (h.piece g.2) (restrict_read a c.j) (restrict_read b c.j))

theorem Equality.matching {φ ψ : Tope} {c : Cover C}
    {a : Value T (c.i ≫ σ)} {b : Value T (c.j ≫ σ)}
    (d : Equality G T p L A ((c.r ≫ c.j) ≫ σ) ((δ.withFace φ).withFace ψ) x y)
    (cube : δ.cubes = γ.cubes) (h : Supports (p.pull σ) δ.topes)
    (g : Geometry p σ φ ψ c)
    (e : read G T p (c.i ≫ σ) x = some a)
    (f : read G T p (c.j ≫ σ) y = some b) : Match c a b := by
  obtain ⟨u, i, r⟩ := map_read e c.l (ζ := (c.r ≫ c.j) ≫ σ)
    (by rw [← Category.assoc, c.meet.w])
  obtain ⟨v, j, s⟩ := map_read f c.r (ζ := (c.r ≫ c.j) ≫ σ) (Category.assoc _ _ _).symm
  exact r.symm.trans ((congrArg Subtype.val (d.equal cube (h.meet g) i j)).trans s)

section Typed
variable (L G T p)

inductive Rule (A : Expr) : {C : BisimplicialSet.{u}} → (C ⟶ G.1) → Context → Expr → Prop where
  | var {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context} {i : Nat}
      {v : Section (ordinalSplit μ) T} :
      Derivable L (.hasType δ (.var i) A) →
      slot G i = some ⟨T, v⟩ → Rule A σ δ (.var i)
  | join {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context}
      {φ ψ : Tope} {x y : Expr} {l : Level} {c : Cover C} :
      Derivable L (.isType δ A l) →
      find p σ φ ψ = some c →
      Rule A (c.i ≫ σ) (δ.withFace φ) x →
      Rule A (c.j ≫ σ) (δ.withFace ψ) y →
      Derivable L (.convTerm ((δ.withFace φ).withFace ψ) x y A) →
      OverlapAgreement (p.pull ((c.r ≫ c.j) ≫ σ)) x y →
      TopeEntails δ.cubes δ.topes (.disj φ ψ) →
      Rule A σ δ (.recOr φ x ψ y)
  | joinEq {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {δ : Context}
      {φ ψ : Tope} {x y : Expr} {l : Level} {c : Cover C} :
      Derivable L (.isType δ A l) →
      find p σ φ ψ = some c →
      Rule A (c.i ≫ σ) (δ.withFace φ) x →
      Rule A (c.j ≫ σ) (δ.withFace ψ) y →
      δ.cubes = γ.cubes → Supports (p.pull σ) δ.topes →
      Equality G T p L A ((c.r ≫ c.j) ≫ σ) ((δ.withFace φ).withFace ψ) x y →
      TopeEntails δ.cubes δ.topes (.disj φ ψ) →
      Rule A σ δ (.recOr φ x ψ y)

variable {L G T p}

theorem Rule.sound (d : Rule G T p L A σ δ x) :
    Derivable L (.hasType δ x A) ∧ ∃ v, read G T p σ x = some v := by
  induction d with
  | var h e =>
    refine ⟨h, ?_⟩
    rw [read, e, Option.bind_some, check_ok]
    exact ⟨_, rfl⟩
  | join f geo _ _ eq agree ent ix iy =>
    obtain ⟨hx, a, ea⟩ := ix
    obtain ⟨hy, b, eb⟩ := iy
    refine ⟨.recOr f hx hy eq ent, ?_⟩
    rw [read, geo, Option.bind_some, ea, Option.bind_some, eb, Option.bind_some]
    exact ⟨_, accept _ _ _ (compatible ea eb agree)⟩
  | joinEq f geo _ _ cube h eq ent ix iy =>
    obtain ⟨hx, a, ea⟩ := ix
    obtain ⟨hy, b, eb⟩ := iy
    refine ⟨.recOrEq f hx hy eq.raw ent, ?_⟩
    rw [read, geo, Option.bind_some, ea, Option.bind_some, eb, Option.bind_some]
    exact ⟨_, accept _ _ _ (eq.matching cube h (found geo) ea eb)⟩

end Typed

/-- A checked overlap yields both the required raw conversion and the
agreement on the actual geometric intersection. -/
theorem Rule.ofConversion {l : Level}
    (formation : Derivable L (.isType δ A l))
    (cube : δ.cubes = γ.cubes) (h : Supports (p.pull σ) δ.topes)
    (geo : find p σ φ ψ = some c)
    (a : Rule G T p L A (c.i ≫ σ) (δ.withFace φ) x)
    (b : Rule G T p L A (c.j ≫ σ) (δ.withFace ψ) y)
    (d : LocalConversion L ((δ.withFace φ).withFace ψ) A x y)
    (ent : TopeEntails δ.cubes δ.topes (.disj φ ψ)) :
    Rule G T p L A σ δ (.recOr φ x ψ y) :=
  .join formation geo a b d.raw (d.agree cube (h.meet (found geo))) ent

end Conversion

section Model

variable {L : UniverseLimits} (I : PartialInterpretation (ordinary μ) L) (atlas : Atlas μ)

def later (γ : Context) (G : Tel μ) (T : RealizedTable μ μ G.1) (e : Expr) :
    Option (Section (ordinalSplit μ) T) :=
  match I.interpOtherTerm γ G T e with
  | some v => some v
  | none => (atlas.points γ G).bind fun p => read G T p (𝟙 G.1) e

def model : PartialInterpretation (ordinary μ) L :=
  { I with interpOtherTerm := later I atlas }

variable {I atlas} {γ : Context} {G : Tel μ} {T : RealizedTable μ μ G.1}
    {x y A : Expr} {φ ψ : Tope} {v : Section (ordinalSplit μ) T}

theorem keep (h : I.interpOtherTerm γ G T x = some v) :
    (model I atlas).interpOtherTerm γ G T x = some v := by
  change later I atlas γ G T x = _
  rw [later, h]

theorem retains (h : I.TermDenotes γ G T x v) :
    (model I atlas).TermDenotes γ G T x v := by
  cases x with
  | var => exact h
  | _ => exact keep h

theorem preserve {j : Judgment} (h : I.Valid j) : (model I atlas).Valid j := by
  cases j with
  | hasType =>
    obtain ⟨G, ok, X, e, u, hx⟩ := h
    exact ⟨G, ok, X, e, u, retains hx⟩
  | convTerm | termEq =>
    obtain ⟨G, ok, X, e, u, hx, hy⟩ := h
    exact ⟨G, ok, X, e, u, retains hx, retains hy⟩
  | _ => exact h

theorem sound {p : Points γ G.1}
    (ctx : I.interpCtx γ = some G) (checked : CheckedContext L γ)
    (depth : G.2.depth = γ.types.length) (ty : I.interpType γ G A = some T)
    (points : atlas.points γ G = some p)
    (miss : I.interpOtherTerm γ G T (.recOr φ x ψ y) = none)
    (d : Rule G T p L A (𝟙 G.1) γ (.recOr φ x ψ y)) :
    Derivable L (.hasType γ (.recOr φ x ψ y) A) ∧
    (model I atlas).Valid (.hasType γ (.recOr φ x ψ y) A) ∧
    ∃ w : Section (ordinalSplit μ) T,
      (model I atlas).TermDenotes γ G T (.recOr φ x ψ y) w ∧
      ∀ {D : BisimplicialSet.{u}} (σ : D ⟶ G.1),
        ∃ u, read G T p σ (.recOr φ x ψ y) = some u ∧ u.val = σ ≫ w.val := by
  obtain ⟨raw, z, r⟩ := d.sound
  have e : (model I atlas).TermDenotes γ G T (.recOr φ x ψ y) z := by
    change later I atlas γ G T (.recOr φ x ψ y) = _
    rw [later, miss]
    exact (show (atlas.points γ G).bind _ = _ by rw [points, Option.bind_some]; exact r)
  exact ⟨raw, ⟨G, ⟨ctx, checked, depth⟩, T, ty, z, e⟩, z, e,
    fun σ => map_read r σ (Category.comp_id σ)⟩

end Model
end
end RzkBridge.Direct.LocalBranches

namespace RzkBridge.Direct.LocalBranches
open Horizontal Substitution
universe u
noncomputable section
variable {μ : Cardinal.{u}} {γ : Context} {G : Tel μ} {p : Points γ G.1}
    {X : RealizedTable μ μ G.1} {C : BisimplicialSet.{u}} {σ : C ⟶ G.1}
    {c : Cover C} {φ ψ : Tope} {i j : Nat}

theorem glueAgain {z : Value X σ} {x y : Expr} (pick : find p σ φ ψ = some c)
    (l : read G X p (c.i ≫ σ) x = some (restrict z c.i))
    (r : read G X p (c.j ≫ σ) y = some (restrict z c.j)) :
    read G X p σ (.recOr φ x ψ y) = some z := by
  have m : Match c (restrict z c.i) (restrict z c.j) := by
    change c.l ≫ c.i ≫ z.val = c.r ≫ c.j ≫ z.val
    rw [← Category.assoc, c.meet.w, Category.assoc]
  rw [read, pick, Option.bind_some, l, Option.bind_some, r, Option.bind_some,
    accept c _ _ m, ← unique c _ _ m z rfl rfl]

local notation "P" => ordinalComprehension μ

theorem piece {D E : BisimplicialSet.{u}} (τ : G.1 ⟶ D) (T : RealizedTable μ μ D)
    (v : Section (ordinalSplit μ) T) (z : Section (ordinalSplit μ) (T.reindex τ))
    (a : E ⟶ G.1)
    (s : slot G i = some ((SectionValues.tagged (P)).pull τ ⟨T, v⟩))
    (h : (a ≫ z.val) ≫ ((P).square τ T).map = (a ≫ τ) ≫ v.val) :
    read G (T.reindex τ) p (a ≫ 𝟙 G.1) (.var i) = some (restrict z a) := by
  have e : slot G i = some ⟨T.reindex τ, (P).reindex τ v⟩ := s
  rw [read, e, Option.bind_some, check_ok]
  erw [Option.map_some]
  apply congrArg some
  apply Subtype.ext
  change (a ≫ 𝟙 G.1) ≫ ((P).reindex τ v).val = a ≫ z.val
  let k := (P).square τ T
  have eq : ((a ≫ τ) ≫ v.val) ≫ T.display.proj = (a ≫ 𝟙 G.1) ≫ τ := by
    rw [Category.assoc, show v.val ≫ T.display.proj = 𝟙 D from v.property, Category.comp_id,
      Category.comp_id]
  apply (k.lift_unique _ _ eq _ ?_ ?_).trans (k.lift_unique _ _ eq _ ?_ h).symm
  · change ((a ≫ 𝟙 G.1) ≫ ((P).reindex τ v).val) ≫ (T.reindex τ).display.proj = _
    rw [Category.assoc, show ((P).reindex τ v).val ≫ (T.reindex τ).display.proj = 𝟙 _ from
      ((P).reindex τ v).property, Category.comp_id]
  · change ((a ≫ 𝟙 G.1) ≫ ((P).reindex τ v).val) ≫ ((P).square τ T).map = _
    have b : ((P).reindex τ v).val ≫ ((P).square τ T).map = τ ≫ v.val := (P).pair_reindex τ v
    rw [Category.assoc, b, Category.comp_id, Category.assoc]
  · change (a ≫ z.val) ≫ (T.reindex τ).display.proj = _
    rw [Category.assoc, show z.val ≫ (T.reindex τ).display.proj = 𝟙 _ from z.property]

end
end RzkBridge.Direct.LocalBranches

namespace RzkBridge.Direct.LocalBranches
open Horizontal IntervalObstruction IntervalTelescope
noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (F : PrefixFace.Change K)
local notation "P" => ordinalComprehension μ
local notation "G" => PrefixFace.tel K F
local notation "T" => PrefixFace.ambient K F
local notation "τ" => PrefixFace.σ K F

private theorem leg {E : BisimplicialSet.{0}} (a : E ⟶ (G).1)
    (k : HorizontalEnds.Pt ⟶ HorizontalEnds.Bit) (f : E ⟶ HorizontalEnds.Pt)
    (e : f ≫ k = a ≫ F.toBase)
    (v : IntervalRecOr.Term K) (b : IntervalRecOr.Result K)
    (h : IntervalBoundary.intoFace K k ≫ b.val =
      (IntervalBoundary.intoFace K k ≫ IntervalBoundary.inc K) ≫ v.val) :
    (a ≫ (PrefixFace.value K F b).val) ≫ ((P).square (τ) (lookupTy K)).map =
      (a ≫ (τ)) ≫ v.val := by
  have t : f ≫ k = (a ≫ PrefixFace.overFace K F) ≫ IntervalBoundary.vertex K := by
    rw [Category.assoc, PrefixFace.overFace_vertex, e]
  have s := IntervalBoundary.sideSquare K k
  have q := s.lift_snd f _ t
  have q' : (a ≫ PrefixFace.overFace K F) ≫ b.val =
      ((a ≫ PrefixFace.overFace K F) ≫ IntervalBoundary.inc K) ≫ v.val := by
    rw [← q, Category.assoc, h, Category.assoc, Category.assoc, Category.assoc]
  have pair : (PrefixFace.value K F b).val ≫ ((P).square (τ) (lookupTy K)).map =
      PrefixFace.overFace K F ≫ b.val := PrefixFace.paired K F b
  rw [Category.assoc, pair, ← Category.assoc, q', Category.assoc a,
    PrefixFace.overFace_inc]

theorem onPrefix (p : Points PrefixFace.key HorizontalEnds.Bit)
    (l : Names p IntervalObstruction.left HorizontalEnds.left) (r : Names p IntervalObstruction.right HorizontalEnds.right)
    {c : Cover (G).1}
    (hit : find (p.pull F.toBase) (𝟙 (G).1) IntervalObstruction.left IntervalObstruction.right = some c)
    {i j : Nat} (s t : IntervalRecOr.Term K)
    (x : Substitution.slot (G) i =
      some ((SectionValues.tagged (P)).pull (τ) ⟨lookupTy K, s⟩))
    (y : Substitution.slot (G) j =
      some ((SectionValues.tagged (P)).pull (τ) ⟨lookupTy K, t⟩)) :
    read (G) (T) (p.pull F.toBase) (𝟙 (G).1) (IntervalRecOr.branches i j) =
      some (PrefixFace.value K F (IntervalRecOr.combine K s t)) := by
  let := c.left
  let := c.right
  have g := found hit
  obtain ⟨u, hl⟩ := namedSquare («τ» := F.toBase) l g.1
  obtain ⟨v, hr⟩ := namedSquare («τ» := F.toBase) r g.2
  apply glueAgain hit
  · exact piece («G» := G) (τ) (lookupTy K) s _ c.i x
      (leg K F c.i _ u hl.w s _ (IntervalRecOr.first_piece K s t))
  · exact piece («G» := G) (τ) (lookupTy K) t _ c.j y
      (leg K F c.j _ v hr.w t _ (IntervalRecOr.second_piece K s t))

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches

open Horizontal Substitution
universe u
noncomputable section

variable {μ : Cardinal.{u}} {C D : BisimplicialSet.{u}}
    {γ δ : Context} {G F : Tel μ} {ρ : TermSubst} {τ : F.1 ⟶ G.1}
    {T : RealizedTable μ μ G.1} {p : Points γ G.1} {q : Points δ F.1}

/-- Change of telescope preserves truth of the guards used for descent. -/
def Tracks (p : Points γ G.1) (q : Points δ F.1) (τ : F.1 ⟶ G.1) : Prop :=
  ∀ ⦃m n : Degree⦄ (z : (F.1.obj m).obj n) (φ : Tope),
    ShapeContexts.holds horizontalInterval ((p.pull τ).row z).val φ ↔
    ShapeContexts.holds horizontalInterval (q.row z).val φ

private def pick (P : Cover C → Prop) : Option (Cover C) := by
  classical
  exact if h : ∃ c, P c then some h.choose else none

theorem Tracks.find_eq (g : Tracks (G := G) (F := F) p q τ)
    {σ : C ⟶ G.1} {ζ : C ⟶ F.1} (h : ζ ≫ τ = σ) (φ ψ : Tope) :
    find p σ φ ψ = find q ζ φ ψ := by
  subst σ
  have same : ∀ {U : BisimplicialSet.{u}} (i : U ⟶ C) (θ : Tope),
      Names (p.pull (ζ ≫ τ)) θ i ↔ Names (q.pull ζ) θ i := by
    intro U i θ
    constructor
    · intro a m n z
      exact (a z).trans (g (((ζ.app m).app n) z) θ)
    · intro a m n z
      exact (a z).trans (g (((ζ.app m).app n) z) θ).symm
  exact congrArg pick (funext fun c => propext (and_congr (same c.i φ) (same c.j ψ)))

local notation "P" => ordinalComprehension μ

private theorem cart {B E : BisimplicialSet.{u}} (f : E ⟶ B) (X : RealizedTable μ μ B)
    {a b : C ⟶ (X.reindex f).display.total}
    (l : a ≫ (X.reindex f).display.proj = b ≫ (X.reindex f).display.proj)
    (r : a ≫ ((P).square f X).map = b ≫ ((P).square f X).map) : a = b := by
  let s := (P).square f X
  have e : (a ≫ s.map) ≫ X.display.proj = (a ≫ (X.reindex f).display.proj) ≫ f := by
    have u : s.map ≫ X.display.proj = (X.reindex f).display.proj ≫ f := s.commutes
    rw [Category.assoc, u, Category.assoc]
  exact (s.lift_unique _ _ e a rfl rfl).trans (s.lift_unique _ _ e b l.symm r.symm).symm

def Sends (G F : Tel μ) (T : RealizedTable μ μ G.1) (q : Points δ F.1)
    (ρ : TermSubst) (τ : F.1 ⟶ G.1) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃v : Section (ordinalSplit μ) T⦄, slot G i = some ⟨T, v⟩ →
    read F (T.reindex τ) q (𝟙 F.1) (ρ i) = some ((P).reindex τ v)

theorem sends_rename {ι : TermRenaming} (r : Renames G F ι τ) :
    Sends G F T q (fun i => .var (ι i)) τ := by
  intro i v e
  have s : slot F (ι i) = some ⟨T.reindex τ, (P).reindex τ v⟩ := r e
  rw [read, s, Option.bind_some, check_ok]
  erw [Option.map_some]
  apply congrArg some
  apply Subtype.ext
  exact Category.id_comp _

theorem checkedSlot {i : Nat} {v : Section (ordinalSplit μ) T}
    (h : (slot G i).bind (check T) = some v) : slot G i = some ⟨T, v⟩ := by
  obtain ⟨⟨Y,a⟩, e, f⟩ := Option.bind_eq_some_iff.mp h
  by_cases same : Y = T
  · subst Y
    rw [check_ok] at f
    cases f
    exact e
  · simp [check, same] at f

variable {σ : C ⟶ G.1} {ζ : C ⟶ F.1}

theorem matchOfPull (c : Cover C)
    {a : Value T (c.i ≫ σ)} {b : Value T (c.j ≫ σ)}
    {u : Value (T.reindex τ) (c.i ≫ ζ)} {v : Value (T.reindex τ) (c.j ≫ ζ)}
    (h : Match c a b) (l : u.val ≫ ((P).square τ T).map = a.val)
    (r : v.val ≫ ((P).square τ T).map = b.val) :
    Match c u v := by
  apply cart τ T
  · rw [Category.assoc, Category.assoc, over, over, ← Category.assoc, c.meet.w, Category.assoc]
  · rw [Category.assoc, Category.assoc, l, r]
    exact h

theorem subst_read (g : Tracks (G := G) (F := F) p q τ)
    (r : Sends G F T q ρ τ) (Ξ : CubeCtx) (h : ζ ≫ τ = σ) {e : Expr}
    {z : Value T σ} (e₀ : read G T p σ e = some z) :
    ∃ w, read F (T.reindex τ) q ζ (e.substTerm Ξ ρ) = some w ∧
      w.val ≫ ((P).square τ T).map = z.val := by
  induction e generalizing C with
  | var i =>
    subst σ
    rw [read] at e₀
    obtain ⟨v, eq, rfl⟩ := Option.map_eq_some_iff.mp e₀
    obtain ⟨u, f, a⟩ := map_read (r (checkedSlot eq)) ζ (Category.comp_id ζ)
    refine ⟨_, f, ?_⟩
    have b : ((P).reindex τ v).val ≫ ((P).square τ T).map = τ ≫ v.val :=
      (P).pair_reindex τ v
    rw [a, Category.assoc, b]
    exact (Category.assoc _ _ _).symm
  | recOr φ x ψ y ix iy =>
    rw [read] at e₀
    obtain ⟨c, pick, rest⟩ := Option.bind_eq_some_iff.mp e₀
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b, hb, eq⟩ := Option.bind_eq_some_iff.mp rest
    by_cases k : Match c a b
    · rw [accept c a b k] at eq
      cases eq
      obtain ⟨u, hu, l⟩ := ix (ζ := c.i ≫ ζ) (by rw [Category.assoc, h]) ha
      obtain ⟨v, hv, t⟩ := iy (ζ := c.j ≫ ζ) (by rw [Category.assoc, h]) hb
      rw [Expr.substTerm, read, ← g.find_eq h, pick, Option.bind_some,
        hu, Option.bind_some, hv, Option.bind_some]
      refine ⟨_, accept c u v (matchOfPull c k l t), ?_⟩
      let := c.left
      let := c.right
      apply (c.covers.isPushout c.meet).hom_ext
      · rw [← Category.assoc, left, left, l]
      · rw [← Category.assoc, right, right, t]
    · rw [reject c a b k] at eq
      cases eq
  | _ => simp only [read, reduceCtorEq] at e₀

theorem subst_section (g : Tracks (G := G) (F := F) p q τ)
    (r : Sends G F T q ρ τ) (Ξ : CubeCtx) {e : Expr}
    {z : Section (ordinalSplit μ) T} (h : read G T p (𝟙 G.1) e = some z) :
    read F (T.reindex τ) q (𝟙 F.1) (e.substTerm Ξ ρ) = some ((P).reindex τ z) := by
  obtain ⟨u, hu, l⟩ := map_read h τ (Category.comp_id τ)
  obtain ⟨v, hv, k⟩ := subst_read g r Ξ (Category.id_comp τ) hu
  rw [hv]
  apply congrArg some
  apply Subtype.ext
  apply cart τ T
  · exact v.property.trans ((P).reindex τ z).property.symm
  · exact k.trans (l.trans ((P).pair_reindex τ z).symm)

/-- A variable image may itself be a covered expression. Duplicating
any successful read over a named cover gives back the same value. -/
theorem repeat_read {φ ψ : Tope} {c : Cover C} {e : Expr} {z : Value T σ}
    (g : Geometry p σ φ ψ c) (h : read G T p σ e = some z) :
    read G T p σ (.recOr φ e ψ e) = some z := by
  obtain ⟨d, ok⟩ := choose g
  obtain ⟨a, u, l⟩ := map_read h d.i rfl
  obtain ⟨b, v, r⟩ := map_read h d.j rfl
  have m : Match d a b := compatible u v (.refl _)
  rw [read, ok, Option.bind_some, u, Option.bind_some, v, Option.bind_some, accept d a b m,
    ← unique d a b m z l.symm r.symm]

theorem Sends.covered {φ ψ : Tope} {c : Cover F.1}
    (r : Sends G F T q ρ τ) (h : Geometry q (𝟙 F.1) φ ψ c) :
    Sends G F T q (fun i => .recOr φ (ρ i) ψ (ρ i)) τ :=
  fun _ _ e => repeat_read h (r e)

/-- The extended context keeps the guard assignment on the old slots. -/
def weakenPoints (p : Points γ G.1) (A : Expr) (X : RealizedTable μ μ G.1) :
    Points (γ.withTerm A) (push G X).1 where
  row := (p.pull X.display.proj).row
  ok := (p.pull X.display.proj).ok

theorem weaken {A : Expr} {X : RealizedTable μ μ G.1}
    {e : Expr} {z : Section (ordinalSplit μ) T}
    (h : read G T p (𝟙 G.1) e = some z) :
    read (push G X) (T.reindex X.display.proj) (weakenPoints (G := G) p A X)
      (𝟙 (push G X).1) (e.renameTerm Nat.succ) =
      some ((P).reindex X.display.proj z) := by
  have g : Tracks (G := G) (F := push G X) p (weakenPoints (G := G) p A X)
      X.display.proj := by intro m n z φ; rfl
  have m := subst_section g (sends_rename (Renames.drop G X)) γ.cubes h
  rw [← Expr.substTerm_id (e.renameTerm Nat.succ) γ.cubes, Expr.substTerm_renameTerm]
  exact m

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches

open Horizontal Substitution

universe u
noncomputable section
variable {μ : Cardinal.{u}} {L : UniverseLimits} {γ : Context}
    {G : Tel μ} {p : Points γ G.1} {T : RealizedTable μ μ G.1}
    {I : PartialInterpretation (ordinary μ) L} {atlas : Atlas μ}
    {x y A : Expr} {v : Section (ordinalSplit μ) T}

/-- Preserve existing reads. An old value at the queried key must
coincide with the locally computed one. Variables use telescope lookup. -/
def Compatible (I : PartialInterpretation (ordinary μ) L)
    (G : Tel μ) (p : Points γ G.1) (T : RealizedTable μ μ G.1) (e : Expr) : Prop :=
  match e with
  | .recOr _ _ _ _ => I.interpOtherTerm γ G T e = none ∨
      I.interpOtherTerm γ G T e = read G T p (𝟙 G.1) e
  | _ => True

theorem denotes (cmp : I.comprehension = ordinalComprehension μ)
    (points : atlas.points γ G = some p)
    (fit : Compatible I G p T x)
    (r : read G T p (𝟙 G.1) x = some v) :
    (model I atlas).TermDenotes γ G T x v := by
  cases x with
  | var i =>
    rw [read] at r
    obtain ⟨u, h, e⟩ := Option.map_eq_some_iff.mp r
    have hu : u = v := by
      apply Subtype.ext
      exact (Category.id_comp u.val).symm.trans (congrArg Subtype.val e)
    subst v
    apply retains
    exact reads_var (I := I) (F := G) (b := ⟨T, u⟩) (i := i) γ (checkedSlot h) cmp
  | recOr φ a ψ b =>
    change later I atlas γ G T (.recOr φ a ψ b) = some v
    rcases fit with miss | old
    · rw [later, miss]
      exact (show (atlas.points γ G).bind _ = _ by rw [points, Option.bind_some]; exact r)
    · rw [later, old, r]
  | _ => simp only [read, reduceCtorEq] at r

/-- The equality proof compares lifts on each piece. The middle terms
of transitivity need a read only on the test where that step is used. -/
theorem Equality.common (d : Equality G T p L A (𝟙 G.1) γ x y)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y) :
    ∃ v : Section (ordinalSplit μ) T, read G T p (𝟙 G.1) x = some v ∧
      read G T p (𝟙 G.1) y = some v := by
  obtain ⟨v, h⟩ := a.sound.2
  obtain ⟨w, k⟩ := b.sound.2
  have e := d.equal rfl (fun _ _ t => (p.pull (𝟙 G.1)).ok t) h k
  exact ⟨v, h, k.trans (congrArg some e.symm)⟩

theorem Equality.valid (d : Equality G T p L A (𝟙 G.1) γ x y)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y)
    (cmp : I.comprehension = ordinalComprehension μ)
    (ctx : I.ContextReady γ G) (ty : I.interpType γ G A = some T)
    (points : atlas.points γ G = some p)
    (fx : Compatible I G p T x) (fy : Compatible I G p T y) :
    Derivable L (.termEq γ x y A) ∧ (model I atlas).Valid (.termEq γ x y A) ∧
    ∃ v : Section (ordinalSplit μ) T, ∀ {C : BisimplicialSet.{u}} (σ : C ⟶ G.1),
      ∃ w, read G T p σ x = some w ∧ read G T p σ y = some w ∧ w.val = σ ≫ v.val := by
  obtain ⟨v, h, k⟩ := d.common a b
  exact ⟨d.raw, ⟨G, ctx, T, ty, v, denotes cmp points fx h, denotes cmp points fy k⟩,
    v, fun σ => by
      obtain ⟨u, r, t⟩ := map_read h σ (Category.comp_id σ)
      obtain ⟨w, s, j⟩ := map_read k σ (Category.comp_id σ)
      exact ⟨u, r, s.trans (congrArg some (Subtype.ext (j.trans t.symm))), t⟩⟩

theorem LocalConversion.common (d : LocalConversion L γ A x y)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y) :
    ∃ v : Section (ordinalSplit μ) T,
      read G T p (𝟙 G.1) x = some v ∧ read G T p (𝟙 G.1) y = some v := by
  have j : Equality G T p L A (𝟙 G.1) γ x y := .step a.sound.1 b.sound.1 d
  exact j.common a b

theorem conversion
    (cmp : I.comprehension = ordinalComprehension μ)
    (ctx : I.ContextReady γ G) (ty : I.interpType γ G A = some T)
    (points : atlas.points γ G = some p)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y)
    (d : LocalConversion L γ A x y)
    (fx : Compatible I G p T x) (fy : Compatible I G p T y) :
    Derivable L (.convTerm γ x y A) ∧ (model I atlas).Valid (.convTerm γ x y A) ∧
    ∃ v : Section (ordinalSplit μ) T, ∀ {C : BisimplicialSet.{u}} (σ : C ⟶ G.1),
      ∃ w, read G T p σ x = some w ∧ read G T p σ y = some w ∧ w.val = σ ≫ v.val := by
  have j : Equality G T p L A (𝟙 G.1) γ x y := .step a.sound.1 b.sound.1 d
  exact ⟨d.raw, (j.valid a b cmp ctx ty points fx fy).2⟩

variable {F : Tel μ} {τ : F.1 ⟶ G.1}
    {ρ : TermSubst}

/-- The substituted pair uses the same pulled section in the new chart.
The target telescope, type and variable images must compute there. -/
theorem Equality.valid_subst (d : Equality G T p L A (𝟙 G.1) γ x y) {Δ : TyCtx} {q : Points (γ.retype Δ) F.1}
    (typed : CheckedTermSubst L γ Δ ρ)
    (g : Tracks (G := G) (F := F) p q τ) (r : Sends G F T q ρ τ)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y)
    (cmp : I.comprehension = ordinalComprehension μ)
    (ctx : I.ContextReady (γ.retype Δ) F)
    (ty : I.interpType (γ.retype Δ) F (A.substTerm γ.cubes ρ) = some (T.reindex τ))
    (points : atlas.points (γ.retype Δ) F = some q)
    (fx : Compatible I F q (T.reindex τ) (x.substTerm γ.cubes ρ))
    (fy : Compatible I F q (T.reindex τ) (y.substTerm γ.cubes ρ)) :
    Derivable L ((Judgment.termEq γ x y A).substTerm Δ ρ) ∧
    (model I atlas).Valid (.termEq (γ.retype Δ) (x.substTerm γ.cubes ρ) (y.substTerm γ.cubes ρ)
        (A.substTerm γ.cubes ρ)) ∧
    ∃ v : Section (ordinalSplit μ) T, read G T p (𝟙 G.1) x = some v ∧
      read G T p (𝟙 G.1) y = some v ∧
      read F (T.reindex τ) q (𝟙 F.1) (x.substTerm γ.cubes ρ) =
        some ((ordinalComprehension μ).reindex τ v) ∧
      read F (T.reindex τ) q (𝟙 F.1) (y.substTerm γ.cubes ρ) =
        some ((ordinalComprehension μ).reindex τ v) := by
  obtain ⟨v, h, k⟩ := d.common a b
  have l := subst_section g r γ.cubes h
  have s := subst_section g r γ.cubes k
  exact ⟨d.raw.substTerm typed, ⟨F, ctx, _, ty, _, denotes cmp points fx l, denotes cmp points fy s⟩, v, h, k, l, s⟩

theorem conversion_subst {Δ : TyCtx} {q : Points (γ.retype Δ) F.1}
    (typed : CheckedTermSubst L γ Δ ρ)
    (g : Tracks (G := G) (F := F) p q τ) (r : Sends G F T q ρ τ)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y)
    (d : LocalConversion L γ A x y)
    (cmp : I.comprehension = ordinalComprehension μ)
    (ctx : I.ContextReady (γ.retype Δ) F)
    (ty : I.interpType (γ.retype Δ) F (A.substTerm γ.cubes ρ) = some (T.reindex τ))
    (points : atlas.points (γ.retype Δ) F = some q)
    (fx : Compatible I F q (T.reindex τ) (x.substTerm γ.cubes ρ))
    (fy : Compatible I F q (T.reindex τ) (y.substTerm γ.cubes ρ)) :
    Derivable L ((Judgment.convTerm γ x y A).substTerm Δ ρ) ∧
    (model I atlas).Valid (.convTerm (γ.retype Δ) (x.substTerm γ.cubes ρ) (y.substTerm γ.cubes ρ)
        (A.substTerm γ.cubes ρ)) ∧
    ∃ v : Section (ordinalSplit μ) T, read G T p (𝟙 G.1) x = some v ∧
      read G T p (𝟙 G.1) y = some v ∧
      read F (T.reindex τ) q (𝟙 F.1) (x.substTerm γ.cubes ρ) =
        some ((ordinalComprehension μ).reindex τ v) ∧
      read F (T.reindex τ) q (𝟙 F.1) (y.substTerm γ.cubes ρ) =
        some ((ordinalComprehension μ).reindex τ v) := by
  have j : Equality G T p L A (𝟙 G.1) γ x y := .step a.sound.1 b.sound.1 d
  exact ⟨d.raw.substTerm typed, (j.valid_subst typed g r a b cmp ctx ty points fx fy).2⟩

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches

open Horizontal Substitution
universe u
noncomputable section
variable {μ : Cardinal.{u}} {γ : Context} {δ : Context} {θ : CubeSubst δ.cubes γ.cubes}
    {B C : BisimplicialSet.{u}} {p : Points γ B} {q : Points δ B}

/-- The target point assignment, evaluated along the syntactic cube map,
recovers the old one in every degree. -/
def CubeRows (θ : CubeSubst δ.cubes γ.cubes) (p : Points γ B)
    (q : Points δ B) : Prop :=
  ∀ ⦃m n : Degree⦄ (w : (B.obj m).obj n),
    ShapeContexts.reindex horizontalInterval θ (q.row w) = p.row w

theorem CubeRows.find_eq (h : CubeRows θ p q) (ζ : C ⟶ B)
    {φ ψ : Tope} (a : φ.checkScope γ.cubes = true) (b : ψ.checkScope γ.cubes = true) :
    find q ζ (φ.subst θ) (ψ.subst θ) = find p ζ φ ψ := by
  have same : ∀ {U : BisimplicialSet.{u}} (i : U ⟶ C) {χ : Tope},
      χ.checkScope γ.cubes = true →
      (Names (q.pull ζ) (χ.subst θ) i ↔ Names (p.pull ζ) χ i) := by
    intro U i χ sc
    have ok := fun {m n : Degree} (z : (C.obj m).obj n) =>
      (ShapeContexts.holds_subst horizontalInterval θ (q.row (((ζ.app m).app n) z)) sc).trans
        (by rw [h]; rfl : ShapeContexts.holds horizontalInterval _ χ ↔
          ShapeContexts.holds horizontalInterval ((p.pull ζ).row z).val χ)
    exact ⟨fun f _ _ z => (f z).trans (ok z), fun f _ _ z => (f z).trans (ok z).symm⟩
  exact congrArg pick (funext fun c => propext (and_congr (same c.i a) (same c.j b)))

theorem CubeRows.read_eq {G : Tel μ} {T : RealizedTable μ μ G.1}
    {p : Points γ G.1} {q : Points δ G.1}
    (h : CubeRows θ p q) {e : Expr} {n : Nat} (sc : e.checkScope γ.cubes n = true)
    (ζ : C ⟶ G.1) : read G T q ζ (e.substCube θ) = read G T p ζ e := by
  induction e generalizing C with
  | recOr φ x ψ y ix iy =>
    simp only [Expr.checkScope, Bool.and_eq_true] at sc
    simp only [Expr.substCube, read, h.find_eq ζ sc.1.1.1 sc.1.2, ix sc.1.1.2, iy sc.2]
  | _ => rfl

variable {G F : Tel μ} {p : Points γ G.1} {q : Points δ F.1}
    {T : RealizedTable μ μ G.1} {τ : F.1 ⟶ G.1}

theorem cube_section (h : CubeRows θ (p.pull τ) q)
    (slots : Renames G F id τ) {e : Expr} {n : Nat} (sc : e.checkScope γ.cubes n = true)
    {v : Section (ordinalSplit μ) T} (r : read G T p (𝟙 G.1) e = some v) :
    read F (T.reindex τ) q (𝟙 F.1) (e.substCube θ) =
      some ((ordinalComprehension μ).reindex τ v) := by
  have same : Tracks (G := G) (F := F) p (p.pull τ) τ := by intro m n w φ; rfl
  have s := subst_section same (sends_rename slots) γ.cubes r
  rw [h.read_eq sc]
  simpa only [id_eq, Expr.substTerm_id] using s

theorem slot_isSome (G : Tel μ) (i : Nat) :
    (slot G i).isSome = decide (i < G.2.depth) := by
  obtain ⟨B, tel⟩ := G
  induction tel generalizing i with
  | base => simp [slot, InterpretedTelescope.lookup, InterpretedTelescope.depth]
  | extend tel X ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [slot, InterpretedTelescope.lookup, Option.isSome_map, InterpretedTelescope.depth,
        Nat.succ_lt_succ_iff]
      exact ih i

variable {ρ : TermSubst} {n : Nat}

/-- Term images are read in the actual target after cube substitution.
Recover their source-guard reads on the same test. -/
theorem Sends.beforeCube (h : CubeRows θ (p.pull τ) q)
    (r : Sends G F T q (ρ.reindexCube θ) τ)
    (sc : ρ.Scoped γ.cubes G.2.depth n) :
    Sends G F T (p.pull τ) ρ τ := by
  intro i v e
  have hi : i < G.2.depth := by
    apply of_decide_eq_true
    rw [← slot_isSome, e]
    rfl
  rw [← h.read_eq (sc hi)]
  exact r e

theorem mixed_section (h : CubeRows θ (p.pull τ) q)
    (r : Sends G F T q (ρ.reindexCube θ) τ)
    (s : ρ.Scoped γ.cubes G.2.depth n) {e : Expr} (sc : e.checkScope γ.cubes G.2.depth = true)
    {v : Section (ordinalSplit μ) T} (a : read G T p (𝟙 G.1) e = some v) :
    read F (T.reindex τ) q (𝟙 F.1) ((e.substTerm γ.cubes ρ).substCube θ) =
      some ((ordinalComprehension μ).reindex τ v) ∧
    read F (T.reindex τ) q (𝟙 F.1) ((e.substCube θ).substTerm δ.cubes (ρ.reindexCube θ)) =
      some ((ordinalComprehension μ).reindex τ v) := by
  have same : Tracks (G := G) (F := F) p (p.pull τ) τ := by intro m k w φ; rfl
  have b := subst_section same (r.beforeCube h s) γ.cubes a
  rw [← Expr.substTerm_substCube, h.read_eq (Expr.checkScope_substTerm s sc)]
  exact ⟨b, b⟩

/-- Couple the semantic calculation to checked substitution of the same
raw judgment. Both substitution orders use the very same reindexed lift. -/
theorem Rule.mixed {L : UniverseLimits} {e A : Expr} {Δ : TyCtx} {Ξ : CubeCtx}
    {θ : CubeSubst Ξ γ.cubes} {q : Points ((γ.retype Δ).substCube θ) F.1}
    (d : Rule G T p L A (𝟙 G.1) γ e)
    (s : CheckedTermSubst L γ Δ ρ)
    (depth : G.2.depth = γ.types.length)
    (sc : e.checkScope γ.cubes γ.types.length = true)
    (rows : CubeRows θ (p.pull τ) q)
    (r : Sends G F T q (ρ.reindexCube θ) τ) :
    let target := (γ.retype Δ).substCube θ
    Derivable L (.hasType target ((e.substTerm γ.cubes ρ).substCube θ)
      ((A.substTerm γ.cubes ρ).substCube θ)) ∧
    Derivable L (.hasType target ((e.substCube θ).substTerm Ξ (ρ.reindexCube θ))
      ((A.substCube θ).substTerm Ξ (ρ.reindexCube θ))) ∧
    ∃ v : Section (ordinalSplit μ) T, read G T p (𝟙 G.1) e = some v ∧
      read F (T.reindex τ) q (𝟙 F.1) ((e.substTerm γ.cubes ρ).substCube θ) =
        some ((ordinalComprehension μ).reindex τ v) ∧
      read F (T.reindex τ) q (𝟙 F.1) ((e.substCube θ).substTerm Ξ (ρ.reindexCube θ)) =
        some ((ordinalComprehension μ).reindex τ v) := by
  obtain ⟨a, v, f⟩ := d.sound
  have raw := a.substTerm_substCube s θ
  have scope := s.scopeProof
  rw [← depth] at scope sc
  exact ⟨raw.1, raw.2, v, f, mixed_section rows r scope sc f⟩

/-- Conditional validity in one interpretation at the source and the common
final key. Both orders require the same target chart and prior-read compatibility. -/
theorem Rule.mixed_valid {L : UniverseLimits} {e A : Expr} {Δ : TyCtx} {Ξ : CubeCtx}
    {θ : CubeSubst Ξ γ.cubes} {q : Points ((γ.retype Δ).substCube θ) F.1}
    {I : PartialInterpretation (ordinary μ) L} {atlas : Atlas μ}
    (d : Rule G T p L A (𝟙 G.1) γ e)
    (s : CheckedTermSubst L γ Δ ρ)
    (sc : e.checkScope γ.cubes γ.types.length = true)
    (rows : CubeRows θ (p.pull τ) q)
    (r : Sends G F T q (ρ.reindexCube θ) τ)
    (cmp : I.comprehension = ordinalComprehension μ)
    (src : I.ContextReady γ G)
    (ty : I.interpType γ G A = some T)
    (points : atlas.points γ G = some p)
    (fit : Compatible I G p T e)
    (dst : I.ContextReady ((γ.retype Δ).substCube θ) F)
    (ty' : I.interpType ((γ.retype Δ).substCube θ) F ((A.substTerm γ.cubes ρ).substCube θ) =
      some (T.reindex τ))
    (points' : atlas.points ((γ.retype Δ).substCube θ) F = some q)
    (fit' : Compatible I F q (T.reindex τ) ((e.substTerm γ.cubes ρ).substCube θ)) :
    let target := (γ.retype Δ).substCube θ
    let J := model I atlas
    J.Valid (.hasType γ e A) ∧
    J.Valid (.hasType target ((e.substTerm γ.cubes ρ).substCube θ)
      ((A.substTerm γ.cubes ρ).substCube θ)) ∧
    J.Valid (.hasType target ((e.substCube θ).substTerm Ξ (ρ.reindexCube θ))
      ((A.substCube θ).substTerm Ξ (ρ.reindexCube θ))) ∧
    ∃ v : Section (ordinalSplit μ) T, J.TermDenotes γ G T e v ∧
      J.TermDenotes target F (T.reindex τ) ((e.substTerm γ.cubes ρ).substCube θ)
        ((ordinalComprehension μ).reindex τ v) ∧
      J.TermDenotes target F (T.reindex τ) ((e.substCube θ).substTerm Ξ (ρ.reindexCube θ))
        ((ordinalComprehension μ).reindex τ v) := by
  obtain ⟨_, _, v, a, b, c⟩ := d.mixed s src.2.2 sc rows r
  have e₀ := denotes cmp points fit a
  have e₁ := denotes cmp points' fit' b
  rw [Expr.substTerm_substCube] at fit'
  have e₂ := denotes cmp points' fit' c
  refine ⟨⟨G, src, T, ty, v, e₀⟩, ⟨F, dst, _, ty', _, e₁⟩, ?_, v, e₀, e₁, e₂⟩
  rw [Expr.substTerm_substCube] at ty'
  exact ⟨F, dst, _, ty', _, e₂⟩

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches

open Horizontal Substitution
universe u
noncomputable section
variable {μ : Cardinal.{u}} {δ : Context}
    {B : BisimplicialSet.{u}} {G F : Tel μ}
    {q : Points δ F.1} {ρ : TermSubst} {τ : F.1 ⟶ G.1}

private abbrev cmp := ordinalComprehension μ

def origin : {B : BisimplicialSet.{u}} → InterpretedTelescope (ordinalSplit μ) B →
    BisimplicialSet.{u}
  | B, .base _ => B
  | _, .extend g _ => origin g

def projection : {B : BisimplicialSet.{u}} → (g : InterpretedTelescope (ordinalSplit μ) B) →
    (B ⟶ origin g)
  | _, .base _ => 𝟙 _
  | _, .extend g T => T.display.proj ≫ projection g

/-- Compute a telescope map from a map to the original base. At each
extension read the replacement in the display pulled along the map so far. -/
def assign (F : Tel μ) (q : Points δ F.1) : {B : BisimplicialSet.{u}} →
    (g : InterpretedTelescope (ordinalSplit μ) B) → (F.1 ⟶ origin g) →
    TermSubst → Option (F.1 ⟶ B)
  | _, .base _, f, _ => some f
  | _, .extend g T, f, ρ => do
    let σ ← assign F q g f (Substitution.tail ρ)
    let v ← read F (T.reindex σ) q (𝟙 F.1) (ρ 0)
    return ((cmp).pair σ T v).val

def Images (G F : Tel μ) (q : Points δ F.1) (ρ : TermSubst) (τ : F.1 ⟶ G.1) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃b : Entry μ G.1⦄, slot G i = some b →
    read F (pull τ b).1 q (𝟙 F.1) (ρ i) = some (pull τ b).2

theorem Images.sends (h : Images G F q ρ τ) (T : RealizedTable μ μ G.1) :
    Sends G F T q ρ τ := fun _ _ e => h e

theorem Images.cons (h : Images G F q (Substitution.tail ρ) τ)
    (T : RealizedTable μ μ G.1) {v : Section (ordinalSplit μ) (T.reindex τ)}
    (r : read F (T.reindex τ) q (𝟙 F.1) (ρ 0) = some v) :
    Images (push G T) F q ρ ((cmp).pair τ T v).val := by
  intro i c e
  cases i with
  | zero =>
    have hc : Substitution.top T = c := Option.some.inj e
    erw [← hc, top_pair]
    exact r
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨d, hd, rfl⟩ := e
    have eq : pull ((cmp).pair τ T v).val (pull T.display.proj d) = pull τ d := by
      erw [← pull_comp]
      exact congrArg (fun f => pull f d) ((cmp).pair τ T v).property
    erw [eq]
    exact h hd

theorem Images.tail (T : RealizedTable μ μ G.1)
    {f : F.1 ⟶ T.display.total} (h : Images (push G T) F q ρ f) :
    Images G F q (Substitution.tail ρ) (f ≫ T.display.proj) := by
  intro i b e
  rw [pull_comp]
  apply h (i := i + 1)
  rw [slot_succ, e]
  rfl

theorem Images.head (T : RealizedTable μ μ G.1)
    {f : F.1 ⟶ T.display.total} (h : Images (push G T) F q ρ f) :
    let σ := f ≫ T.display.proj
    ∃ v : Section (ordinalSplit μ) (T.reindex σ),
      read F (T.reindex σ) q (𝟙 F.1) (ρ 0) = some v ∧ ((cmp).pair σ T v).val = f := by
  let σ := f ≫ T.display.proj
  let v := (cmp).unpair σ T ⟨f, rfl⟩
  have e : ((cmp).pair σ T v).val = f := congrArg Subtype.val ((cmp).pair_unpair _ _ _)
  refine ⟨v, ?_, e⟩
  have r := h (i := 0) (b := Substitution.top T) rfl
  erw [← e, top_pair] at r
  exact r

theorem assign_iff {f : F.1 ⟶ origin G.2} :
    assign F q G.2 f ρ = some τ ↔ τ ≫ projection G.2 = f ∧ Images G F q ρ τ := by
  obtain ⟨B, g⟩ := G
  induction g generalizing ρ with
  | base B =>
    constructor
    · intro r
      have a : f = τ := Option.some.inj r
      exact ⟨(Category.comp_id τ).trans a.symm, by intro i b e; cases e⟩
    · rintro ⟨e, _⟩
      exact congrArg some (e.symm.trans (Category.comp_id τ))
  | @extend B g T ih =>
    change assign F q (.extend g T) f ρ = some τ ↔
      τ ≫ T.display.proj ≫ projection g = f ∧ Images (push ⟨B, g⟩ T) F q ρ τ
    simp only [assign, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨σ, a, v, b, rfl⟩
      obtain ⟨e, h⟩ := ih.mp a
      refine ⟨?_, h.cons T b⟩
      have eq : ((cmp).pair σ T v).val ≫ T.display.proj = σ := ((cmp).pair σ T v).property
      rw [← Category.assoc, eq, e]
    · rintro ⟨e, h⟩
      obtain ⟨v, a, eq⟩ := Images.head (G := ⟨B,g⟩) (F := F) (f := τ) T h
      have t := Images.tail (G := ⟨B,g⟩) (F := F) (f := τ) T h
      have o : (τ ≫ T.display.proj) ≫ projection g = f :=
        (Category.assoc τ T.display.proj (projection g)).trans e
      exact ⟨τ ≫ T.display.proj, ih.mpr ⟨o, t⟩, v, a, eq⟩

theorem Images.rename {ι : TermRenaming} (h : Renames G F ι τ) :
    Images G F q (fun i => .var (ι i)) τ := by
  intro i b e
  obtain ⟨T, v⟩ := b
  exact sends_rename h e

theorem assign_id :
    assign F q F.2 (projection F.2) Expr.var = some (𝟙 F.1) :=
  (assign_iff (G := F)).mpr ⟨Category.id_comp _, Images.rename (Renames.refl F)⟩

variable {ε : Context} {W : Tel μ} {r : Points ε W.1} {η : TermSubst} {σ : W.1 ⟶ F.1}

theorem Images.comp (h : Images G F q ρ τ) (k : Images F W r η σ)
    (t : Tracks (G := F) (F := W) q r σ) :
    Images G W r (fun i => (ρ i).substTerm δ.cubes η) (σ ≫ τ) := by
  intro i b e
  rw [pull_comp]
  exact subst_section t (k.sends _) δ.cubes (h e)

theorem assign_comp {f : F.1 ⟶ origin G.2} {g : W.1 ⟶ origin F.2}
    (a : assign F q G.2 f ρ = some τ) (b : assign W r F.2 g η = some σ)
    (t : Tracks (G := F) (F := W) q r σ) :
    assign W r G.2 (σ ≫ f) (fun i => (ρ i).substTerm δ.cubes η) = some (σ ≫ τ) := by
  obtain ⟨e, h⟩ := (assign_iff (G := G)).mp a
  exact (assign_iff (G := G)).mpr ⟨by rw [Category.assoc, e],
    h.comp ((assign_iff (G := F)).mp b).2 t⟩

theorem assign_single (T : RealizedTable μ μ F.1) (a : Expr) :
    assign F q (push F T).2 (projection F.2) (.single a) =
      (read F T q (𝟙 F.1) a).map fun v => v.val := by
  simp only [push, assign, Option.bind_eq_bind, Option.pure_def]
  change (assign F q F.2 (projection F.2) Expr.var).bind (fun σ =>
    (read F (T.reindex σ) q (𝟙 F.1) a).bind fun v => some ((cmp).pair σ T v).val) = _
  rw [assign_id, Option.bind_some]
  have e : ∀ v : Section (ordinalSplit μ) T, ((cmp).pair (𝟙 F.1) T v).val = v.val := by
    intro v
    have id : (cmp).reindex (𝟙 F.1) v = v := (cmp).reindex_id v
    have t : ((cmp).pair (𝟙 F.1) T ((cmp).reindex (𝟙 F.1) v)).val = v.val :=
      ((cmp).pair_reindex _ v).trans (Category.id_comp _)
    exact (congrArg (fun u => ((cmp).pair (𝟙 F.1) T u).val) id.symm).trans t
  change (read F T q (𝟙 F.1) a).bind (fun v => some ((cmp).pair (𝟙 F.1) T v).val) = _
  cases read F T q (𝟙 F.1) a with
  | none => rfl
  | some v => exact congrArg some (e v)

theorem Rule.single {L : UniverseLimits} {a A : Expr} {T : RealizedTable μ μ F.1}
    (h : Rule F T q L A (𝟙 F.1) δ a)
    (sc : a.checkScope δ.cubes δ.types.length = true) :
    CheckedTermSubst L (δ.withTerm A) δ.types (.single a) ∧
    ∃ v : Section (ordinalSplit μ) T, read F T q (𝟙 F.1) a = some v ∧
      assign F q (push F T).2 (projection F.2) (.single a) = some v.val ∧
      Images (push F T) F q (.single a) v.val := by
  obtain ⟨d, v, hv⟩ := h.sound
  have e : assign F q (push F T).2 (projection F.2) (.single a) = some v.val := by
    rw [assign_single, hv]
    rfl
  exact ⟨.single d sc, v, hv, e, ((assign_iff (G := push F T)).mp e).2⟩

/-- For scoped substitutions the assignment itself is unchanged when
the cube reindexing recovers the original rows on the target telescope. -/
theorem assign_cube {θ : CubeSubst ε.cubes δ.cubes} {s : Points ε F.1}
    {n : Nat} (h : CubeRows θ q s) (sc : ρ.Scoped δ.cubes G.2.depth n)
    (f : F.1 ⟶ origin G.2) :
    assign F s G.2 f (ρ.reindexCube θ) = assign F q G.2 f ρ := by
  apply Option.ext
  intro τ
  rw [assign_iff (G := G), assign_iff (G := G)]
  apply and_congr_right
  intro _
  have eq : ∀ ⦃i : Nat⦄ ⦃b : Entry μ G.1⦄, slot G i = some b →
      read F (pull τ b).1 s (𝟙 F.1) (ρ.reindexCube θ i) =
      read F (pull τ b).1 q (𝟙 F.1) (ρ i) := by
    intro i b e
    have hi : i < G.2.depth := by
      apply of_decide_eq_true
      rw [← slot_isSome, e]
      rfl
    exact h.read_eq (sc hi) (𝟙 F.1)
  exact ⟨fun a _ _ e => (eq e).symm.trans (a e), fun a _ _ e => (eq e).trans (a e)⟩

/-- Agreement with an existing semantic substitution uses local
computability at the pulled table. A denotation alone need not be local. -/
theorem Images.of_replaces {L : UniverseLimits}
    {I : PartialInterpretation (ordinary μ) L} {atlas : Atlas μ}
    (s : Replaces I G F ρ τ)
    (cmp : I.comprehension = ordinalComprehension μ)
    (ctx : I.ContextReady δ F) (points : atlas.points δ F = some q)
    (ready : ∀ ⦃i : Nat⦄ ⦃b : Entry μ G.1⦄, slot G i = some b →
      Compatible I F q (pull τ b).1 (ρ i) ∧
      (read F (pull τ b).1 q (𝟙 F.1) (ρ i)).isSome = true) :
    Images G F q ρ τ := by
  intro i b e
  obtain ⟨fit, h⟩ := ready e
  obtain ⟨v, r⟩ := Option.isSome_iff_exists.mp h
  have old : (model I atlas).TermDenotes δ F (pull τ b).1 (ρ i) (pull τ b).2 :=
    retains ((s e).here ctx)
  exact r.trans (congrArg some ((model I atlas).termDenotes_unique
    (denotes cmp points fit r) old))

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches
open Horizontal
noncomputable section

variable {μ : Cardinal.{0}} {W : World μ PointedSyntax.L}
    {atlas : Atlas μ} {γ : Context} {G : Tel μ} {Q : Program μ} {ops : LocalOps G}
    {T : RealizedTable μ μ G.1} {t A : Expr}

/-- Local descent as a last resort in the common replay model. -/
def shared (W : World μ PointedSyntax.L) (atlas : Atlas μ) :=
  model (Weakened.model W) atlas

theorem mounted {s : Mounted.Case} (h : Mounted.Proof W s) :
    Derivable PointedSyntax.L s.raw ∧ (shared W atlas).Valid s.raw ∧ Mounted.Action W s := by
  obtain ⟨d, v, a⟩ := Composite.shared h
  exact ⟨d, preserve (Weakened.preserve (Extensions.preserve v)), a⟩

theorem readyAt (hit : W.charts γ = Q γ) (s : Selected PointedSyntax.L Q γ ops) :
    (shared W atlas).ContextReady γ G := by
  apply Extensions.ready
  refine ⟨?_, s.checked, s.depth⟩
  change (W.atContext γ).interpCtx γ = some G
  have live : (W.charts γ).isSome := by rw [hit, s.found]; rfl
  rw [World.atContext, ite_eq_left live]
  change (W.charts γ).map Sigma.fst = some G
  rw [hit, s.found, Option.map_some]

theorem typeAt (hit : W.charts γ = Q γ) (s : Selected PointedSyntax.L Q γ ops)
    (ty : ops.ty A = some T) : (shared W atlas).interpType γ G A = some T := by
  apply Weakened.keep
  apply Composite.keep
  exact (World.type_at (W := W) (G := G) (a := A) hit
    (by rw [s.found]; rfl)).trans ((s.type (H := W.H) A).trans ty)

theorem denotesAt {v : Section (ordinalSplit μ) T}
    (hit : W.charts γ = Q γ) (s : Selected PointedSyntax.L Q γ ops)
    (h : (model (interpret PointedSyntax.L W.H Q) atlas).TermDenotes γ G T t v) :
    (shared W atlas).TermDenotes γ G T t v := by
  have old := World.term_at (W := W) (G := G) (X := T) (a := t) hit
    (by rw [s.found]; rfl)
  have e : (shared W atlas).interpOtherTerm γ G T t =
      (model (interpret PointedSyntax.L W.H Q) atlas).interpOtherTerm γ G T t := by
    change later W.model atlas γ G T t = later (interpret PointedSyntax.L W.H Q) atlas γ G T t
    rw [later, old, later]
  cases t with
  | var => exact h
  | _ => exact e.trans h

theorem atChart {j : Judgment} (hit : W.charts j.context = Q j.context)
    (s : Selected PointedSyntax.L Q j.context ops)
    (v : (model (interpret PointedSyntax.L W.H Q) atlas).Valid j) :
    (shared W atlas).Valid j := by
  have old := World.selected_chart (W := W) (j := j) hit s rfl
  have lift : (interpret PointedSyntax.L W.H Q).Valid j → (shared W atlas).Valid j :=
    fun e => preserve (Weakened.preserve (Extensions.preserve (Composite.preserve (old.mpr e))))
  have uniq : ∀ F, (model (interpret PointedSyntax.L W.H Q) atlas).ContextReady
      j.context F → F = G :=
    fun _ h => Option.some.inj (h.1.symm.trans (s.ready (H := W.H)).1)
  have ty : ∀ {A : Expr} {Z : RealizedTable μ μ G.1},
      (model (interpret PointedSyntax.L W.H Q) atlas).interpType j.context G A = some Z →
      (shared W atlas).interpType j.context G A = some Z :=
    fun {A} {_} e => typeAt hit s ((s.type (H := W.H) A).symm.trans e)
  cases j with
  | hasType =>
    obtain ⟨F, ok, X, e, u, h⟩ := v
    have same := uniq F ok
    subst F
    exact ⟨G, readyAt hit s, X, ty e, u, denotesAt hit s h⟩
  | convTerm | termEq =>
    obtain ⟨F, ok, X, e, u, h, k⟩ := v
    have same := uniq F ok
    subst F
    exact ⟨G, readyAt hit s, X, ty e, u, denotesAt hit s h, denotesAt hit s k⟩
  | _ => exact lift v

private theorem termMiss {φ ψ : Tope} {x y : Expr}
    (I : PartialInterpretation (ordinary μ) PointedSyntax.L)
    (ok : I.ContextReady γ G) (ty : I.interpType γ G A = some T)
    (miss : I.interpOtherTerm γ G T (.recOr φ x ψ y) = none) :
    ¬ I.Valid (.hasType γ (.recOr φ x ψ y) A) := by
  rintro ⟨F, ctx, Z, e, v, h⟩
  have hf := Option.some.inj (ctx.1.symm.trans ok.1)
  subst F
  have hz := Option.some.inj (e.symm.trans ty)
  subst Z
  change I.interpOtherTerm γ G T (.recOr φ x ψ y) = some v at h
  cases h.symm.trans miss

/-- An actual miss at the selected chart cannot be repaired by reading
the same raw term at another telescope or display. -/
theorem missingAt {φ ψ : Tope} {x y : Expr}
    (hit : W.charts γ = Q γ) (s : Selected PointedSyntax.L Q γ ops)
    (ty : ops.ty A = some T) (miss : ops.term T (.recOr φ x ψ y) = none) :
    ¬ (Weakened.model W).Valid (.hasType γ (.recOr φ x ψ y) A) := by
  refine termMiss (G := G) (T := T) (Weakened.model W) ?_ ?_ ?_
  · exact readyAt (W := W) (atlas := W.atlas) hit s
  · exact typeAt (W := W) (atlas := W.atlas) hit s ty
  · change W.model.interpOtherTerm γ G T (.recOr φ x ψ y) = none
    exact (World.term_at (W := W) (G := G) (X := T) (a := .recOr φ x ψ y)
      hit (by rw [s.found]; rfl)).trans ((s.term (H := W.H) T _).trans miss)

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches
open Horizontal Substitution
universe u
noncomputable section
variable {μ : Cardinal.{u}} {L : UniverseLimits} {δ : Context}
    {G F W : Tel μ} {q : Points δ F.1}
    {I : PartialInterpretation (ordinary μ) L} {atlas : Atlas μ}
    {a : Expr} {b : Entry μ F.1}

/-- The same local section after a renaming, in any chart which tracks the guards. -/
theorem read_rename {η : TermRenaming} {τ : W.1 ⟶ F.1}
    {γ : Context} {p : Points γ W.1}
    (s : read F b.1 q (𝟙 F.1) a = some b.2)
    (r : Renames F W η τ) (g : Tracks (G := F) (F := W) q p τ) :
    read W (pull τ b).1 p (𝟙 W.1) (a.renameTerm η) = some (pull τ b).2 := by
  have h := subst_section g (sends_rename r) δ.cubes s
  rw [← Expr.substTerm_id (a.renameTerm η) δ.cubes, Expr.substTerm_renameTerm]
  exact h

/-- Only joins need a chart condition. The older substitution interface
quantifies over every ready context, even at a fixed telescope. -/
def Charts (I : PartialInterpretation (ordinary μ) L) (atlas : Atlas μ)
    (F : Tel μ) (q : Points δ F.1) (a : Expr) (b : Entry μ F.1) : Prop :=
  match a with
  | .recOr .. =>
    ∀ ⦃W : Tel μ⦄ ⦃η : TermRenaming⦄ ⦃τ : W.1 ⟶ F.1⦄, Renames F W η τ →
      ∀ ⦃γ : Context⦄, I.ContextReady γ W →
      ∃ p, atlas.points γ W = some p ∧ Tracks (G := F) (F := W) q p τ ∧
        Compatible I W p (pull τ b).1 (a.renameTerm η)
  | _ => True

theorem stable (cmp : I.comprehension = ordinalComprehension μ)
    (s : read F b.1 q (𝟙 F.1) a = some b.2)
    (charts : Charts I atlas F q a b) :
    Substitution.Stable (model I atlas) F a b := by
  cases a with
  | var i =>
    rw [read] at s
    obtain ⟨v, h, e⟩ := Option.map_eq_some_iff.mp s
    have hv : v = b.2 := Subtype.ext
      ((Category.id_comp v.val).symm.trans (congrArg Subtype.val e))
    subst v
    exact stable_var cmp (checkedSlot h)
  | recOr φ x ψ y =>
    intro W η τ r γ ok
    obtain ⟨p, points, g, fit⟩ := charts r ok
    exact denotes cmp points fit (read_rename (b := b) s r g)
  | _ => simp only [read, reduceCtorEq] at s

theorem Images.replaces {ρ : TermSubst} {σ : F.1 ⟶ G.1}
    (h : Images G F q ρ σ)
    (cmp : I.comprehension = ordinalComprehension μ)
    (m : ∀ ⦃i : Nat⦄ ⦃c : Entry μ G.1⦄, slot G i = some c →
      Charts I atlas F q (ρ i) (pull σ c)) :
    Replaces (model I atlas) G F ρ σ :=
  fun _ _ e => stable cmp (h e) (m e)

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches
open Horizontal Substitution
universe u
noncomputable section
variable {μ : Cardinal.{u}} {δ : Context} {G F : Tel μ}
    {q : Points δ F.1} {ρ : TermSubst} {τ : F.1 ⟶ G.1}
private abbrev ord := ordinalComprehension μ

theorem Images.lift (s : Images G F q ρ τ)
    (T : RealizedTable μ μ G.1) (a : Expr) :
    Images (push G T) (push F (T.reindex τ)) (weakenPoints (G := F) q a (T.reindex τ))
      ρ.lift ((ord).square τ T).map := by
  intro i c e
  cases i with
  | zero =>
    have hc : Substitution.top T = c := Option.some.inj e
    rw [← hc, top_square]
    have id := Images.rename (q := weakenPoints (G := F) q a (T.reindex τ))
      (Renames.refl (push F (T.reindex τ))) (i := 0)
      (b := Substitution.top (T.reindex τ)) rfl
    rw [pull_id] at id
    exact id
  | succ i =>
    erw [slot_succ, Option.map_eq_some_iff] at e
    obtain ⟨d, hd, rfl⟩ := e
    have eq : pull ((ord).square τ T).map (pull T.display.proj d) =
        pull (T.reindex τ).display.proj (pull τ d) := by
      erw [← pull_comp, ← pull_comp]
      exact congrArg (fun f => pull f d) ((ord).square τ T).commutes
    erw [eq]
    exact weaken (A := a) (X := T.reindex τ) (s hd)

/-- Extending by a dependent binder computes the chosen comprehension
square. The old replacements weaken and slot zero is the new variable. -/
theorem assign_lift {f : F.1 ⟶ origin G.2}
    (s : assign F q G.2 f ρ = some τ)
    (T : RealizedTable μ μ G.1) (a : Expr) :
    assign (push F (T.reindex τ)) (weakenPoints (G := F) q a (T.reindex τ))
      (push G T).2 ((T.reindex τ).display.proj ≫ f) ρ.lift =
      some ((ord).square τ T).map := by
  obtain ⟨e, h⟩ := (assign_iff (G := G)).mp s
  apply (assign_iff (G := push G T)).mpr
  refine ⟨?_, h.lift T a⟩
  change ((ord).square τ T).map ≫ T.display.proj ≫ projection G.2 = _
  have comm : ((ord).square τ T).map ≫ T.display.proj =
      (T.reindex τ).display.proj ≫ τ := ((ord).square τ T).commutes
  erw [← Category.assoc, comm, Category.assoc, e]
  rfl

/-- Compute the same square using the lifted, cube-substituted images of
the checked substitution. The binder display is supplied independently. -/
theorem assign_lift_cube {L : UniverseLimits} {γ : Context} {Δ : TyCtx}
    {Ξ : CubeCtx} {θ : CubeSubst Ξ γ.cubes} {p : Points (γ.retype Δ) F.1}
    {r : Points ((γ.retype Δ).substCube θ) F.1}
    {f : F.1 ⟶ origin G.2} {A : Expr} {l : Level}
    (typed : CheckedTermSubst L γ Δ ρ)
    (ty : Derivable L (.isType (γ.retype Δ) (A.substTerm γ.cubes ρ) l))
    (sc : A.checkScope γ.cubes γ.types.length = true)
    (depth : G.2.depth = γ.types.length)
    (rows : CubeRows θ p r)
    (s : assign F p G.2 f ρ = some τ)
    (T : RealizedTable μ μ G.1) :
    let a := (A.substCube θ).substTerm Ξ (ρ.reindexCube θ)
    let q' := weakenPoints (G := F) r a (T.reindex τ)
    CheckedTermSubst L ((γ.substCube θ).withTerm (A.substCube θ))
      ((.id, a) :: ((γ.retype Δ).substCube θ).types) (ρ.reindexCube θ).lift ∧
    assign (push F (T.reindex τ)) q' (push G T).2
      ((T.reindex τ).display.proj ≫ f) (ρ.reindexCube θ).lift =
      some ((ord).square τ T).map ∧
    assign (push F (T.reindex τ)) q' (push G T).2
      ((T.reindex τ).display.proj ≫ f) (ρ.lift.reindexCube θ) =
      some ((ord).square τ T).map := by
  have h := typed.scopeProof
  rw [← depth] at h
  have m := (assign_cube (G := G) rows h f).trans s
  refine ⟨typed.liftTerm_substCube ty sc θ, assign_lift (G := G) m T _, ?_⟩
  rw [TermSubst.lift_reindexCube]
  exact assign_lift (G := G) m T _

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches
open Horizontal Substitution Formation
universe u
noncomputable section
variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {δ : Context} {Γ : TyCtx} {G F : Tel μ} {q : Points δ F.1}
    {ρ : TermSubst} {τ : F.1 ⟶ G.1}

private theorem variableCode {l : Level} {a : Expr} {b : Entry μ F.1}
    (ty : UniverseType L δ.types a l)
    (h : read F b.1 q (𝟙 F.1) a = some b.2) :
    reads (initial L H (fun _ _ => F.1)) δ F a b := by
  obtain ⟨_, p, _⟩ := ty
  cases p with
  | univ => cases h
  | @var i _ _ =>
    rw [read] at h
    obtain ⟨v, k, e⟩ := Option.map_eq_some_iff.mp h
    have hv : v = b.2 := Subtype.ext
      ((Category.id_comp v.val).symm.trans (congrArg Subtype.val e))
    subst v
    exact reads_var (i := i) δ (checkedSlot k) rfl

theorem Images.moves (r : Images G F q ρ τ)
    (src : Slots L H Γ G) (dst : Slots L H δ.types F)
    (codes : CodeImages L Γ δ.types ρ) :
    Moves H Γ δ.types G F ρ τ where
  src := src
  dst := dst
  codes := codes
  decoded := by
    intro i l e v
    let J := initial L H (fun _ _ => F.1)
    have z := r (i := i) (b := ⟨_, v.code⟩) v.lookup
    have w := variableCode (H := H) (F := F) (b := pull τ ⟨_, v.code⟩) (codes e) z
    erw [pull_code (H := H)] at w
    obtain ⟨_, c, h, hc⟩ := dst.member (ctx := δ) (base := fun _ _ => F.1) (codes e)
    have same : c = H.subst τ v.code := J.termDenotes_unique hc w
    exact h.trans (congrArg some ((congrArg (H.decode _) same).trans (H.decode_subst τ v.code)))

/-- The raw binder, its actual formation evaluations and the semantic
substitution under it use the same input substitution and annotation. -/
theorem assign_binder {γ : Context} {Δ : TyCtx} {p : Points (γ.retype Δ) F.1}
    {f : F.1 ⟶ origin G.2} {A : Expr} {l : Level}
    (large : μ.IsInaccessible)
    (typed : CheckedTermSubst L γ Δ ρ)
    (d : Form H γ.types A l)
    (src : Slots L H γ.types G) (dst : Slots L H Δ F)
    (codes : CodeImages L γ.types Δ ρ)
    (s : assign F p G.2 f ρ = some τ) :
    let a := A.substTerm γ.cubes ρ
    Derivable L (.isType (γ.retype Δ) a l) ∧
    CheckedTermSubst L (γ.withTerm A) ((.id, a) :: Δ) ρ.lift ∧
    ∃ (hl : L.Allows l) (T : RealizedTable μ μ G.1),
      T.Small (H.size (index L l hl)) ∧
      evaluate H large γ.types G A = some T ∧
      evaluate H large Δ F a = some (T.reindex τ) ∧
      assign (push F (T.reindex τ)) (weakenPoints (G := F) p a (T.reindex τ))
        (push G T).2 ((T.reindex τ).display.proj ≫ f) ρ.lift =
        some ((ordinalComprehension μ).square τ T).map := by
  have m := ((assign_iff (G := G)).mp s).2.moves src dst codes
  have form := d.substitute (Ξ := γ.cubes) codes
  have raw := form.erase (ctx := γ.retype Δ) typed.target rfl
  obtain ⟨hl, T, e, small⟩ := d.compute (hμ := large) src
  exact ⟨raw, typed.liftTerm raw (d.scope _), hl, T, small, e,
    d.natural (Ξ := γ.cubes) m e, assign_lift (G := G) s T _⟩

end
end RzkBridge.Direct.LocalBranches

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.LocalBranches
open Horizontal Substitution Formation
universe u
noncomputable section
variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    {atlas : Atlas μ} {γ : Context} {Δ : TyCtx} {G F : Tel μ} {p : Points γ G.1}
    {q : Points (γ.retype Δ) F.1} {T : RealizedTable μ μ G.1} {l : Level}
    {ρ : TermSubst} {τ : F.1 ⟶ G.1} {A x y : Expr}

theorem compatibleFormation {t : Expr} :
    Compatible (Formation.model (L := L) H large base) G p T t := by
  cases t with
  | recOr => exact .inl rfl
  | _ => trivial

theorem slotsOfTelescope
    (d : Telescope H γ.types)
    (h : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (ok : CheckedContext L γ) :
    (Formation.model H large base).ContextReady γ G ∧ Slots L H γ.types G := by
  obtain ⟨W, e, dep, slots, _⟩ := d.compute (hμ := large) (base γ.cubes γ.topes)
  have same := Option.some.inj (e.symm.trans h)
  subst W
  exact ⟨⟨h, ok, dep⟩, slots⟩

/-- A checked substitution between computed telescopes. The evaluator
itself supplies the annotation at the target and has no competing joins. -/
theorem Equality.formation {f : F.1 ⟶ origin G.2}
    (d : Equality G T p L A (𝟙 G.1) γ x y)
    (a : Rule G T p L A (𝟙 G.1) γ x) (b : Rule G T p L A (𝟙 G.1) γ y)
    (src : Telescope H γ.types) (dst : Telescope H Δ)
    (gs : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (ft : telescope H large (base γ.cubes γ.topes) Δ = some F)
    (form : Form H γ.types A l) (e : evaluate H large γ.types G A = some T)
    (typed : CheckedTermSubst L γ Δ ρ)
    (codes : CodeImages L γ.types Δ ρ)
    (points : atlas.points γ G = some p) (points' : atlas.points (γ.retype Δ) F = some q)
    (s : assign F q G.2 f ρ = some τ) (g : Tracks (G := G) (F := F) p q τ) :
    let J := model (Formation.model H large base) atlas
    let j := Judgment.termEq γ x y A
    Derivable L j ∧ J.Valid j ∧ Derivable L (j.substTerm Δ ρ) ∧ J.Valid (j.substTerm Δ ρ) ∧
    ∃ v : Section (ordinalSplit μ) T, read G T p (𝟙 G.1) x = some v ∧
      read G T p (𝟙 G.1) y = some v ∧
      read F (T.reindex τ) q (𝟙 F.1) (x.substTerm γ.cubes ρ) =
        some ((ordinalComprehension μ).reindex τ v) ∧
      read F (T.reindex τ) q (𝟙 F.1) (y.substTerm γ.cubes ρ) =
        some ((ordinalComprehension μ).reindex τ v) := by
  obtain ⟨ctx, left⟩ := slotsOfTelescope (base := base) (γ := γ) src gs d.raw.checkedContext
  obtain ⟨ctx', right⟩ := slotsOfTelescope (base := base) (γ := γ.retype Δ) dst ft typed.target
  have images := ((assign_iff (G := G)).mp s).2
  have m := images.moves left right codes
  have ty := form.natural (Ξ := γ.cubes) m e
  have h := d.valid a b rfl ctx e points compatibleFormation compatibleFormation
  exact ⟨h.1, h.2.1, d.valid_subst typed g (images.sends T) a b rfl ctx' ty points'
    compatibleFormation compatibleFormation⟩

end
end RzkBridge.Direct.LocalBranches
