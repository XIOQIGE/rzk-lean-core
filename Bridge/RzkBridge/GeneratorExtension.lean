module

public import RzkBridge.GluingBound
public import RzkBridge.GluingLifting
public import RzkBridge.OrdinalExtension
public import RzkBridge.TransportCorrection

/-!
# Small Reedy displays extend across boundary–horn generators

For the actual generators, transport and relative correction supply the
Reedy lifting property of the same projection that has small fibers and
recovers the prescribed display. This suffices for fibrancy of the space
of ordinal codes without an extension hypothesis.
-/

@[expose] public section

open CategoryTheory Limits Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u v

namespace GeneratorTransport

variable {X Y E : BisimplicialSet.{u}} {j : X ⟶ Y} [Mono j] {g : GeneratorHomotopy j}

/-- Every choice of transport gives a Reedy fibration over the new base. -/
theorem glued_reedy {p : E ⟶ X} (t : GeneratorTransport g p) (hp : IsReedyFibration p) :
    IsReedyFibration (DisplayGluing.forget j p (pullback.snd p g.reset) t.comparison ≫
      pullback.snd p g.reset) :=
  DisplayGluing.isReedyFibration j p _ _ t.comparison_snd
    (isReedyFibration_of_isPullback (IsPullback.of_hasPullback p g.reset) hp)
    (fun i => t.exists_correction hp i)

variable {κ : Cardinal.{v}} (A : SmallReedyDisplay X κ) (t : GeneratorTransport g A.proj)

/-- Extend the given display with the same strict fiber bound. -/
noncomputable def gluedDisplay (hκ : ℵ₀ ≤ κ) : SmallReedyDisplay Y κ where
  total := DisplayGluing.total j A.proj (pullback.snd A.proj g.reset) t.comparison
  proj := DisplayGluing.forget j A.proj _ t.comparison ≫ pullback.snd A.proj g.reset
  reedy := t.glued_reedy A.reedy
  small := t.glued_small A hκ

/-- Restrict along the original map, with the prescribed old projection. -/
theorem glued_isPullback (hκ : ℵ₀ ≤ κ) :
    IsPullback (DisplayGluing.includeOld j A.proj _ t.comparison t.comparison_snd)
      A.proj (t.gluedDisplay A hκ).proj j :=
  DisplayGluing.isPullback j A.proj _ _ t.comparison_snd

end GeneratorTransport

/-- Small displays extend across the exterior boundary–horn generators
at every infinite bound, including singular cardinals. -/
theorem extendsSmallReedyDisplays {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ExtendsSmallReedyDisplays κ := by
  intro X Y j hj A
  let : Mono j := mono_of_reedyGeneratingTrivialCofibrations hj
  obtain ⟨g, ⟨t⟩⟩ := exists_generatorTransport hj A.reedy
  exact ⟨t.gluedDisplay A hκ, _, t.glued_isPullback A hκ⟩

/-- The ordinal classifier is Reedy fibrant when its ambient bound
contains the given infinite bound. -/
theorem ordinalCodes_fibrant {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (le : κ ≤ μ) :
    IsReedyFibrant (ordinalCodes κ μ) :=
  (ordinalCodes_fibrant_iff le).mpr (extendsSmallReedyDisplays hκ)

end RzkBridge
