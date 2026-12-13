module

public import RzkBridge.GeneratorGluing
public import RzkBridge.BisimplexLiftBound

/-!
# The fiber bound for gluing along a monomorphism

Over a fixed bisimplex of the codomain, a glued cell is determined by its
new cell and its old lift. The old lift has a common domain given by the
pullback of the original monomorphism along the fixed bisimplex.
-/

public section

open CategoryTheory Limits Opposite Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.DisplayGluing

universe u v

variable {X Y E F T : BisimplicialSet.{u}}
variable {j : X ⟶ Y} {p : E ⟶ X} {q : F ⟶ Y} {c : E ⟶ F}

private noncomputable def Pair.oldLift (s : Pair j p q c T) {y : T ⟶ Y}
    (h : s.a ≫ q = y) : {b : pullback y j ⟶ E // b ≫ p = pullback.snd y j} := by
  subst y
  exact ⟨s.b, s.base⟩

private theorem Pair.eq_of_oldLift_eq {s t : Pair j p q c T} {y : T ⟶ Y}
    (hs : s.a ≫ q = y) (ht : t.a ≫ q = y) (ha : s.a = t.a)
    (hb : s.oldLift hs = t.oldLift ht) : s = t := by
  rcases s with ⟨a, b, _, _⟩
  rcases t with ⟨a', b', _, _⟩
  dsimp only at ha hs ht
  subst a'
  subst y
  have h : b = b' := congrArg Subtype.val hb
  subst b'
  rfl

variable (j p q c)

/-- A glued fiber embeds in the product of the new fiber and the lifts over
the fixed old-base pullback. -/
noncomputable def fiberEmbedding {m n : Degree} (y : (Y.obj m).obj n) :
    Fiber (forget j p q c ≫ q) y ↪
      Fiber q y × {b : pullback (bisimplexMap y) j ⟶ E //
        b ≫ p = pullback.snd (bisimplexMap y) j} := by
  let newCell (s : Fiber (forget j p q c ≫ q) y) : Fiber q y :=
    ⟨((forget j p q c).app m).app n s.val, s.property⟩
  have base_eq (s : Fiber (forget j p q c ≫ q) y) : s.val.a ≫ q = bisimplexMap y := by
    have h := congrArg bisimplexMap (newCell s).property
    rwa [bisimplexMap_natural q, bisimplexMap_forget_apply] at h
  let embed (s : Fiber (forget j p q c ≫ q) y) :=
    (newCell s, s.val.oldLift (base_eq s))
  refine ⟨embed, ?_⟩
  intro s t h
  apply Subtype.ext
  have ha := congrArg (fun f : Fiber q y => bisimplexMap f.val) (congrArg Prod.fst h)
  change bisimplexMap (((forget j p q c).app m).app n s.val) =
    bisimplexMap (((forget j p q c).app m).app n t.val) at ha
  rw [bisimplexMap_forget_apply, bisimplexMap_forget_apply] at ha
  exact Pair.eq_of_oldLift_eq (base_eq s) (base_eq t) ha (congrArg Prod.snd h)

/-- Projection to the new cell is exactly the forgetful map. -/
theorem fiberEmbedding_fst_val {m n : Degree} (y : (Y.obj m).obj n)
    (s : Fiber (forget j p q c ≫ q) y) :
    ((fiberEmbedding j p q c y s).1).val = ((forget j p q c).app m).app n s.val := by
  unfold fiberEmbedding
  rfl

/-- Gluing preserves a common infinite strict bound on the fibers. -/
theorem hasSmallFibers [Mono j] {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ)
    (hp : HasSmallFibers p κ) (hq : HasSmallFibers q κ) :
    HasSmallFibers (forget j p q c ≫ q) κ := by
  intro m n y
  apply (lift_le.mpr (mk_le_of_injective (fiberEmbedding j p q c y).injective)).trans_lt
  rw [mk_prod, lift_id, lift_id, lift_mul]
  exact mul_lt_of_lt (aleph0_le_lift.mpr hκ) (hq y)
    (mk_lifts_lt_of_mono_bisimplex hκ (pullback.fst (bisimplexMap y) j) p hp
      (pullback.snd (bisimplexMap y) j))

end RzkBridge.DisplayGluing

namespace RzkBridge

universe u v

variable {X Y : BisimplicialSet.{u}} {j : X ⟶ Y} {κ : Cardinal.{v}}

/-- The glued map over the generator codomain inherits the strict bound
of the original display. The estimate works for every choice of transport. -/
theorem GeneratorTransport.glued_small [Mono j] {g : GeneratorHomotopy j}
    (A : SmallReedyDisplay X κ) (t : GeneratorTransport g A.proj) (hκ : ℵ₀ ≤ κ) :
    HasSmallFibers (DisplayGluing.forget j A.proj (pullback.snd A.proj g.reset) t.comparison ≫
      pullback.snd A.proj g.reset) κ := by
  exact DisplayGluing.hasSmallFibers j A.proj (pullback.snd A.proj g.reset) t.comparison hκ
    A.small (g.preliminary A).display.small

/-- One projection over the generator codomain is both small and cartesian
over the prescribed domain. See `GeneratorTransport.glued_reedy` in
`GeneratorExtension` for the lifting property of this projection. -/
theorem SmallReedyDisplay.exists_boundedGeneratorGluing (A : SmallReedyDisplay X κ)
    (hj : reedyGeneratingTrivialCofibrations j) (hκ : ℵ₀ ≤ κ) :
    ∃ (g : GeneratorHomotopy j) (t : GeneratorTransport g A.proj)
      (G : BisimplicialSet.{u}) (a : A.total ⟶ G) (d : G ⟶ pullback A.proj g.reset),
      a ≫ d = t.comparison ∧ IsPullback a A.proj (d ≫ pullback.snd A.proj g.reset) j ∧
      HasSmallFibers (d ≫ pullback.snd A.proj g.reset) κ := by
  let : Mono j := mono_of_reedyGeneratingTrivialCofibrations hj
  obtain ⟨g, ⟨t⟩⟩ := exists_generatorTransport hj A.reedy
  exact ⟨g, t, _, _, _, DisplayGluing.includeOld_forget j A.proj _ _ t.comparison_snd,
    DisplayGluing.isPullback j A.proj _ _ t.comparison_snd, t.glued_small A hκ⟩

end RzkBridge
