module

public import RzkBridge.Endpoints

/-!
# The two sides of the vertical interval

The endpoints form a constant two-point bisimplicial set. A map out of its
product with a cylinder is determined by its restriction to each side.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u

/-- The two vertices of the vertical interval, with all degeneracies. -/
abbrev verticalSides : BisimplicialSet.{u} :=
  (Functor.const Degree).obj ((Functor.const Degree).obj (ULift.{u} (Fin 2)))

/-- Include each side as the constant simplex at the corresponding vertex. -/
def verticalSidesInclusion : verticalSides.{u} ⟶ verticalInterval :=
  (Functor.const Degree).map
    { app n := ↾fun k => SSet.stdSimplex.const 1 k.down n
      naturality := by intros; rfl }

instance : Mono verticalSidesInclusion.{u} := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m =>
    (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 ?_
  intro k l h
  apply ULift.ext
  exact congrArg (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom 0) h

/-- Include `B` into the side indexed by `k`. -/
noncomputable def verticalSide (B : BisimplicialSet.{u}) (k : Fin 2) : B ⟶ B ⊗ verticalSides :=
  { app m := lift (𝟙 (B.obj m)) { app _ := ↾fun _ => ULift.up k }
    naturality := by intros; rfl }

@[reassoc (attr := simp)]
theorem verticalSide_inclusion (B : BisimplicialSet.{u}) (k : Fin 2) :
    verticalSide B k ≫ (B ◁ verticalSidesInclusion) = verticalEndpoint B k := rfl

@[reassoc (attr := simp)]
theorem verticalSide_fst (B : BisimplicialSet.{u}) (k : Fin 2) :
    verticalSide B k ≫ fst B verticalSides = 𝟙 B := rfl

@[reassoc (attr := simp)]
theorem verticalSide_whiskerRight {B C : BisimplicialSet.{u}} (f : B ⟶ C) (k : Fin 2) :
    verticalSide B k ≫ (f ▷ verticalSides) = f ≫ verticalSide C k := rfl

/-- Two maps from an object with a side coordinate agree if they agree on both sides. -/
theorem verticalSide_hom_ext {B E : BisimplicialSet.{u}} {f g : B ⊗ verticalSides ⟶ E}
    (h : ∀ k, verticalSide B k ≫ f = verticalSide B k ≫ g) : f = g := by
  ext m n : 2
  apply ConcreteCategory.hom_ext
  rintro ⟨b, ⟨k⟩⟩
  exact types_congr_hom (NatTrans.congr_app (NatTrans.congr_app (h k) m) n) b

/-- Assemble the homotopies `f` and `g` on the sides at `0` and `1`, respectively. -/
def verticalSideCylinder {B E : BisimplicialSet.{u}} (f g : B ⊗ verticalInterval ⟶ E) :
    (B ⊗ verticalSides) ⊗ verticalInterval ⟶ E where
  app m :=
    { app n := ↾fun x => if x.1.2.down = 0 then (f.app m).app n (x.1.1, x.2)
        else (g.app m).app n (x.1.1, x.2)
      naturality := by
        intro n n' a
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨b, ⟨k⟩⟩, t⟩
        change (if k = 0 then _ else _) = (E.obj m).map a (if k = 0 then _ else _)
        by_cases hk : k = 0
        · simpa only [ite_eq_left hk] using! types_congr_hom ((f.app m).naturality a) (b, t)
        · simpa only [ite_eq_right hk] using! types_congr_hom ((g.app m).naturality a) (b, t) }
  naturality := by
    intro m m' a
    ext n : 1
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨b, ⟨k⟩⟩, t⟩
    change (if k = 0 then _ else _) = (E.map a).app n (if k = 0 then _ else _)
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using! types_congr_hom (NatTrans.congr_app (f.naturality a) n) (b, t)
    · simpa only [ite_eq_right hk] using! types_congr_hom (NatTrans.congr_app (g.naturality a) n) (b, t)

@[reassoc (attr := simp)]
theorem verticalSideCylinder_zero {B E : BisimplicialSet.{u}}
    (f g : B ⊗ verticalInterval ⟶ E) :
    (verticalSide B 0 ▷ verticalInterval) ≫ verticalSideCylinder f g = f := by
  ext m n : 2
  apply ConcreteCategory.hom_ext
  rintro ⟨b, t⟩
  rfl

@[reassoc (attr := simp)]
theorem verticalSideCylinder_one {B E : BisimplicialSet.{u}}
    (f g : B ⊗ verticalInterval ⟶ E) :
    (verticalSide B 1 ▷ verticalInterval) ≫ verticalSideCylinder f g = g := by
  ext m n : 2
  apply ConcreteCategory.hom_ext
  rintro ⟨b, t⟩
  rfl

/-- Two maps on the cylinder over the sides agree if their two homotopies agree. -/
theorem verticalSideCylinder_hom_ext {B E : BisimplicialSet.{u}}
    {f g : (B ⊗ verticalSides) ⊗ verticalInterval ⟶ E}
    (h : ∀ k, (verticalSide B k ▷ verticalInterval) ≫ f =
      (verticalSide B k ▷ verticalInterval) ≫ g) : f = g := by
  ext m n : 2
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨b, ⟨k⟩⟩, t⟩
  exact types_congr_hom (NatTrans.congr_app (NatTrans.congr_app (h k) m) n) (b, t)

end RzkBridge
