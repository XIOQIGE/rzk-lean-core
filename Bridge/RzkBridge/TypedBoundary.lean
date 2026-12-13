import RzkBridge.GluingSquare
import RzkBridge.ReedyClosure

/-!
# Restriction at a specified boundary value

Glue the identity display on the face to the ambient display by the
prescribed section. The old lift is forced, so forgetting is injective.
This construction and its size estimate need only a mono. Relative
Reedy lifting for the result is a separate question.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge

universe u v

variable {Γ S E T U : BisimplicialSet.{u}}

/-- A boundary value is typed over the specified inclusion at this display. -/
structure TypedBoundary (j : S ⟶ Γ) (q : E ⟶ Γ) where
  val : S ⟶ E
  over : val ≫ q = j

namespace TypedBoundary

variable {j : S ⟶ Γ} {q : E ⟶ Γ} (a : TypedBoundary j q)

/-- Test agreement on every square into the face. -/
def Agrees {σ : T ⟶ Γ} (z : Over q σ) : Prop :=
  ∀ ⦃D : BisimplicialSet.{u}⦄ (i : D ⟶ T) (x : D ⟶ S), i ≫ σ = x ≫ j → i ≫ z.val = x ≫ a.val

theorem agrees_iff {σ : T ⟶ Γ} {i : U ⟶ T} {x : U ⟶ S} (h : IsPullback i x σ j)
    (z : Over q σ) : a.Agrees z ↔ i ≫ z.val = x ≫ a.val := by
  refine ⟨fun e => e i x h.w, fun e D k y w => ?_⟩
  rw [← h.lift_fst k y w, Category.assoc, e, ← Category.assoc, h.lift_snd]

theorem Agrees.precomp {a : TypedBoundary j q} {σ : T ⟶ Γ} {z : Over q σ}
    (h : a.Agrees z) (f : U ⟶ T) : a.Agrees (precompose z f) := by
  intro D i x w
  exact (Category.assoc _ _ _).symm.trans
    (h (i ≫ f) x ((Category.assoc _ _ _).trans w))

noncomputable abbrev total := DisplayGluing.total j (𝟙 S) q a.val

noncomputable abbrev forget : a.total ⟶ E := DisplayGluing.forget j (𝟙 S) q a.val

noncomputable abbrev proj : a.total ⟶ Γ := a.forget ≫ q

/-- The inclusion does not introduce any witness choices. -/
instance forget_mono : Mono a.forget := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun m =>
    (NatTrans.mono_iff_mono_app _).mpr fun n => (mono_iff_injective _).mpr ?_
  intro s t e
  have eq := congrArg bisimplexMap e
  change bisimplexMap (((a.forget.app m).app n) s) =
    bisimplexMap (((a.forget.app m).app n) t) at eq
  rw [forget, DisplayGluing.bisimplexMap_forget_apply,
    DisplayGluing.bisimplexMap_forget_apply] at eq
  refine DisplayGluing.Pair.eq_of_comp s t eq ?_
  have base (z : (a.total.obj m).obj n) : z.b = pullback.snd _ _ :=
    (Category.comp_id _).symm.trans z.base
  rw [base s, base t, DisplayGluing.Pair.comparePullbacks_snd]

theorem small {κ : Cardinal.{v}} (hq : HasSmallFibers q κ) : HasSmallFibers a.proj κ := by
  intro m n b
  let embed : Fiber a.proj b ↪ Fiber q b :=
    ⟨fun z => ⟨(a.forget.app m).app n z.val, z.property⟩,
      fun _ _ e => Subtype.ext (injective_of_mono ((a.forget.app m).app n)
        (congrArg Subtype.val e))⟩
  exact lt_of_le_of_lt (Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective embed.injective)) (hq b)

variable [Mono j]

omit [Mono j] in
private theorem comm : a.val ≫ q = 𝟙 S ≫ j :=
  a.over.trans (Category.id_comp _).symm

noncomputable def boundary : S ⟶ a.total :=
  DisplayGluing.includeOld j (𝟙 S) q a.val a.comm

theorem boundary_forget : a.boundary ≫ a.forget = a.val :=
  DisplayGluing.includeOld_forget j (𝟙 S) q a.val a.comm

theorem cartesian : IsPullback a.boundary (𝟙 S) a.proj j :=
  DisplayGluing.isPullback j (𝟙 S) q a.val a.comm

theorem compute (z : T ⟶ a.total) (x : T ⟶ S) (h : z ≫ a.proj = x ≫ j) :
    z = x ≫ a.boundary := by
  have e : a.cartesian.lift z x h = x :=
    (Category.comp_id _).symm.trans (a.cartesian.lift_snd z x h)
  exact (a.cartesian.lift_fst z x h).symm.trans (congrArg (· ≫ a.boundary) e)

variable {σ : T ⟶ Γ}

noncomputable def underlying (z : Over a.proj σ) : Over q σ :=
  ⟨z.val ≫ a.forget, (Category.assoc _ _ _).trans z.property⟩

theorem underlying_agrees (z : Over a.proj σ) : a.Agrees (a.underlying z) := by
  intro D i x h
  change i ≫ z.val ≫ a.forget = x ≫ a.val
  rw [← Category.assoc, a.compute (i ≫ z.val) x (by rw [Category.assoc, z.property, h]),
    Category.assoc, a.boundary_forget]

private theorem exists_over (z : Over q σ) (hz : a.Agrees z) :
    ∃ f : Over a.proj σ, a.underlying f = z := by
  have h := IsPullback.of_hasPullback σ j
  obtain ⟨f, ⟨hf, _⟩, _⟩ := DisplayGluing.existsUnique_map j (𝟙 S) q a.val a.comm h z.val
    (pullback.snd σ j) z.property (Category.comp_id _) ((a.agrees_iff h z).mp hz).symm
  refine ⟨⟨f, ?_⟩, Subtype.ext hf⟩
  change f ≫ a.forget ≫ q = σ
  rw [← Category.assoc, show f ≫ a.forget = z.val from hf, z.property]

/-- The section correspondence on an arbitrary test over the base. -/
noncomputable def sections (σ : T ⟶ Γ) : Over a.proj σ ≃ {z : Over q σ // a.Agrees z} :=
  Equiv.ofBijective (fun z => ⟨a.underlying z, a.underlying_agrees z⟩)
    ⟨fun _ _ e => Subtype.ext ((cancel_mono a.forget).mp
      (congrArg (fun z => z.val.val) e)), fun z => by
        obtain ⟨f, hf⟩ := a.exists_over z.val z.property
        exact ⟨f, Subtype.ext hf⟩⟩

theorem sections_val (z : Over a.proj σ) :
    (a.sections σ z).val.val = z.val ≫ a.forget := rfl

theorem sections_precompose (z : Over a.proj σ) (f : U ⟶ T) :
    (a.sections (f ≫ σ) (precompose z f)).val = precompose (a.sections σ z).val f :=
  Subtype.ext (Category.assoc _ _ _)

theorem extend_precompose (z : Over q σ) (h : a.Agrees z) (f : U ⟶ T) :
    (a.sections (f ≫ σ)).symm ⟨precompose z f, h.precomp f⟩ =
      precompose ((a.sections σ).symm ⟨z, h⟩) f := by
  apply (a.sections (f ≫ σ)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [a.sections_precompose, Equiv.apply_symm_apply]

end TypedBoundary

end RzkBridge
