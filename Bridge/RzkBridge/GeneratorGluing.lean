module

public import RzkBridge.DisplayGluing
public import RzkBridge.GeneratorTransport

/-!
# Cartesian recovery along the original generator

When the probe factors through the subobject, the first projection of its
pullback is invertible. Thus the old lift in a compatible pair determines
the entire pair, even when the comparison collapses different old lifts.
This recovers the old display over the generator. The size bound and Reedy
lifting for the new projection are separate obligations.
-/

public section

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u v

variable {X Y E F T : BisimplicialSet.{u}}

namespace DisplayGluing

variable (j : X ⟶ Y) (p : E ⟶ X) (q : F ⟶ Y) (c : E ⟶ F)
  (w : c ≫ q = p ≫ j) [Mono j]

private noncomputable def recover (s : Pair j p q c T) (x : T ⟶ X)
    (h : s.a ≫ q = x ≫ j) : T ⟶ E :=
  pullback.lift (𝟙 T) x (by rw [Category.id_comp, h]) ≫ s.b

include w in
private theorem ofOld_injective :
    Function.Injective (ofOld j p q c w (T := T)) := by
  intro e e' he
  have hr (s : Pair j p q c T) (h : s.a ≫ q = (e ≫ p) ≫ j) (f : T ⟶ E)
      (hf : s = ofOld j p q c w f) : recover j p q c s (e ≫ p) h = f := by
    subst s
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ f = f
    rw [pullback.lift_fst_assoc, Category.id_comp]
  have h : (ofOld j p q c w e).a ≫ q = (e ≫ p) ≫ j := by
    change (e ≫ c) ≫ q = _
    rw [Category.assoc, w, Category.assoc]
  exact (hr _ h e rfl).symm.trans (hr _ h e' he)

include w in
private theorem ofOld_eq (s : Pair j p q c T) (e : T ⟶ E)
    (ha : e ≫ c = s.a) (hb : pullback.fst (s.a ≫ q) j ≫ e = s.b) :
    ofOld j p q c w e = s := by
  rcases s with ⟨a, b, _, _⟩
  dsimp only at ha hb
  subst a
  simp only [ofOld, Pair.mk.injEq, true_and]
  exact heq_of_eq hb

include w in
private theorem exists_old (s : Pair j p q c T) (x : T ⟶ X)
    (h : s.a ≫ q = x ≫ j) :
    ∃ e : T ⟶ E, ofOld j p q c w e = s ∧ e ≫ p = x := by
  let k := pullback.lift (𝟙 T) x (show 𝟙 T ≫ s.a ≫ q = x ≫ j by rw [Category.id_comp, h])
  have hk : k ≫ pullback.fst _ _ = 𝟙 T := pullback.lift_fst _ _ _
  have hk' : pullback.fst _ _ ≫ k = 𝟙 _ := by
    rw [← cancel_mono (pullback.fst (s.a ≫ q) j), Category.assoc, hk,
      Category.comp_id, Category.id_comp]
  refine ⟨k ≫ s.b, ofOld_eq j p q c w s _ ?_ ?_, ?_⟩
  · rw [Category.assoc, s.compat, ← Category.assoc, hk, Category.id_comp]
  · rw [← Category.assoc, hk', Category.id_comp]
  · rw [Category.assoc, s.base]
    exact pullback.lift_snd _ _ _

/-- The comparison factors through a cartesian square over the original mono. -/
theorem isPullback :
    IsPullback (includeOld j p q c w) p (forget j p q c ≫ q) j := by
  have comm : includeOld j p q c w ≫ forget j p q c ≫ q = p ≫ j := by
    rw [← Category.assoc, includeOld_forget, w]
  refine IsPullback.of_forall_isPullback_app fun m =>
    IsPullback.of_forall_isPullback_app fun n =>
      (Types.isPullback_iff _ _ _ _).mpr ⟨congr_app (congr_app comm m) n, ?_, ?_⟩
  · rintro e e' ⟨he, _⟩
    rw [includeOld_apply, includeOld_apply] at he
    have eq := ofOld_injective j p q c w he
    exact (bisimplexEquiv _ _ E).symm.injective eq
  · intro s x hs
    have h : (Pair.a s) ≫ q = bisimplexMap x ≫ j := by
      have eq := congrArg bisimplexMap hs
      change bisimplexMap ((q.app m).app n (((forget j p q c).app m).app n s)) =
        bisimplexMap ((j.app m).app n x) at eq
      rwa [bisimplexMap_natural q, bisimplexMap_forget_apply, bisimplexMap_natural j] at eq
    obtain ⟨e, he, hp⟩ := exists_old j p q c w s _ h
    refine ⟨bisimplexEquiv _ _ E e, ?_, ?_⟩
    · rw [includeOld_apply]
      exact (congrArg (ofOld j p q c w) ((bisimplexEquiv _ _ E).symm_apply_apply e)).trans he
    · apply (bisimplexEquiv _ _ X).symm.injective
      change bisimplexMap ((p.app m).app n (bisimplexEquiv _ _ E e)) = bisimplexMap x
      rw [bisimplexMap_natural]
      exact (congrArg (· ≫ p) ((bisimplexEquiv _ _ E).symm_apply_apply e)).trans hp

end DisplayGluing

/-- Apply cartesian gluing to the transport comparison. The right projection
is a map over the codomain, with no assertion yet about Reedy lifting. -/
theorem SmallReedyDisplay.exists_generatorGluing {j : X ⟶ Y} {κ : Cardinal.{v}}
    (A : SmallReedyDisplay X κ) (hj : reedyGeneratingTrivialCofibrations j) :
    ∃ (g : GeneratorHomotopy j) (t : GeneratorTransport g A.proj)
      (G : BisimplicialSet.{u}) (a : A.total ⟶ G) (d : G ⟶ pullback A.proj g.reset),
      a ≫ d = t.comparison ∧ IsPullback a A.proj (d ≫ pullback.snd A.proj g.reset) j := by
  let : Mono j := mono_of_reedyGeneratingTrivialCofibrations hj
  obtain ⟨g, ⟨t⟩⟩ := exists_generatorTransport hj A.reedy
  exact ⟨g, t, _, _, _, DisplayGluing.includeOld_forget j A.proj _ _ t.comparison_snd,
    DisplayGluing.isPullback j A.proj _ _ t.comparison_snd⟩

end RzkBridge
