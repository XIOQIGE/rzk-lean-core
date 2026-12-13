module

public import RzkBridge.BisimplicialPullback
public import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

/-!
# Dependent sums of small Reedy displays

The display of the sum is the composite projection (Shulman, §5).
Regularity enters only in the bound on its bidegree fibers. Substitution
uses actual cartesian squares, with no equality of pullback choices.
-/

open CategoryTheory Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.SmallReedyDisplay

universe u v

variable {Γ E F X Y : BisimplicialSet.{u}} {κ : Cardinal.{v}}

/-- Split a point of the composite fiber into its intermediate point
and an element of the fiber over that point. -/
def sigmaFiber (p : E ⟶ Γ) (q : F ⟶ E) {m n : Degree} (b : (Γ.obj m).obj n) :
    Fiber (q ≫ p) b ≃ Σ a : Fiber p b, Fiber q a.val where
  toFun z := ⟨⟨(q.app m).app n z.val, z.property⟩, ⟨z.val, rfl⟩⟩
  invFun z := ⟨z.2.val, (congrArg ((p.app m).app n ·) z.2.property).trans z.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨z, hz⟩⟩
    change (q.app m).app n z = a at hz
    subst a
    rfl

/-- Restrict both components along horizontal and vertical operators. -/
def mapPair (p : E ⟶ Γ) (q : F ⟶ E) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') {b : (Γ.obj m).obj n}
    (z : Σ a : Fiber p b, Fiber q a.val) :
    Σ a : Fiber p (mapCell Γ α β b), Fiber q a.val :=
  ⟨mapFiber p α β z.1, mapFiber q α β z.2⟩

theorem sigmaFiber_natural (p : E ⟶ Γ) (q : F ⟶ E) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') {b : (Γ.obj m).obj n} (z : Fiber (q ≫ p) b) :
    sigmaFiber p q _ (mapFiber (q ≫ p) α β z) = mapPair p q α β (sigmaFiber p q b z) := by
  apply (sigmaFiber p q _).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

variable (A : SmallReedyDisplay Γ κ) (B : SmallReedyDisplay A.total κ)

theorem sigma_small {m n : Degree} (b : (Γ.obj m).obj n) (reg : κ.IsRegular) :
    Cardinal.lift.{v} #(Fiber (B.proj ≫ A.proj) b) < Cardinal.lift.{u} κ := by
  rw [Cardinal.mk_congr (sigmaFiber A.proj B.proj b), Cardinal.mk_sigma, Cardinal.lift_sum]
  apply Cardinal.sum_lt_lift_of_isRegular reg.lift
  · simpa only [Cardinal.lift_umax] using A.small b
  · exact fun a => B.small a.val

/-- The original total space now lies over Γ via the composed map. -/
def sigma (reg : κ.IsRegular) : SmallReedyDisplay Γ κ where
  total := B.total
  proj := B.proj ≫ A.proj
  reedy := isReedyFibration_comp B.reedy A.reedy
  small b := sigma_small A B b reg

/-- Base change in two stages yields a base change of the sum. -/
def sigmaBaseChange (reg : κ.IsRegular) {σ : X ⟶ Γ} (a : CartesianDisplay A σ)
    (b : CartesianDisplay B a.original) : CartesianDisplay (A.sigma B reg) σ where
  display := a.display.sigma b.display reg
  original := b.original
  cartesian := b.cartesian.paste_vert a.cartesian

/-- A generalized section of p over the substitution σ. -/
abbrev Over (p : E ⟶ Γ) (σ : X ⟶ Γ) := {a : X ⟶ E // a ≫ p = σ}

variable {p : E ⟶ Γ} {q : F ⟶ E} {σ : X ⟶ Γ}

def precompose (a : Over p σ) (f : Y ⟶ X) : Over p (f ≫ σ) :=
  ⟨f ≫ a.val, by rw [Category.assoc, a.property]⟩

/-- Generalized terms of the sum, with the second section over the
actual first section. The maps need no choice of pullbacks. -/
def sigmaSections (p : E ⟶ Γ) (q : F ⟶ E) (σ : X ⟶ Γ) :
    Over (q ≫ p) σ ≃ Σ a : Over p σ, Over q a.val where
  toFun z := ⟨⟨z.val ≫ q, by rw [Category.assoc, z.property]⟩, ⟨z.val, rfl⟩⟩
  invFun z := ⟨z.2.val, by rw [← Category.assoc, z.2.property, z.1.property]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨z, hz⟩⟩
    change z ≫ q = a at hz
    subst a
    rfl

def pair (a : Over p σ) (b : Over q a.val) : Over (q ≫ p) σ :=
  (sigmaSections p q σ).symm ⟨a, b⟩

theorem projections_pair (a : Over p σ) (b : Over q a.val) :
    sigmaSections p q σ (pair a b) = ⟨a, b⟩ :=
  (sigmaSections p q σ).apply_symm_apply _

theorem pair_projections (z : Over (q ≫ p) σ) :
    pair ((sigmaSections p q σ) z).1 ((sigmaSections p q σ) z).2 = z :=
  (sigmaSections p q σ).symm_apply_apply z

theorem pair_precompose (a : Over p σ) (b : Over q a.val) (f : Y ⟶ X) :
    precompose (pair a b) f = pair (precompose a f) (precompose b f) := rfl

theorem projections_precompose (z : Over (q ≫ p) σ) (f : Y ⟶ X) :
    sigmaSections p q (f ≫ σ) (precompose z f) =
      ⟨precompose ((sigmaSections p q σ) z).1 f, precompose ((sigmaSections p q σ) z).2 f⟩ := by
  apply (sigmaSections p q (f ≫ σ)).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

end RzkBridge.SmallReedyDisplay
