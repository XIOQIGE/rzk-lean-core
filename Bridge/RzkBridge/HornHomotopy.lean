module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import LeanFormalizations.Quasicategories.RightHornTerminalPrism

/-!
# A contraction zigzag preserving a horn

On the ordered vertices, both the identity and the reset to the horn index
`i` are pointwise below `v ↦ max v i`. Interpolating along the simplicial
interval gives two homotopies. Each output vertex is either its original
value or `i`, so both homotopies preserve every face used to form the horn.

The identity leg uses Keima Akasaka's `rightHornPrismClamp` and its
evaluation and lower endpoint theorems from
[RightHornTerminalPrism](https://github.com/higher-category-formalization/lean-formalizations/blob/b4b82f1af5714721432eeb9dc467bbf7db74385a/LeanFormalizations/Quasicategories/RightHornTerminalPrism.lean#L29-L92).
The other leg starts at the constant vertex. Only preservation of
the horn arm is needed, including for index zero. The MIT option
applies to the shared library. Copyright (c) 2026 The lean-formalizations
contributors. See `Bridge/tests/LEAN-FORMALIZATIONS-LICENSE-MIT`.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace RzkBridge

universe u

open SSet
open LeanFormalizations.Quasicategories

variable (n : ℕ) (i : Fin (n + 2))

private def fromIndex : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun x := if x.2 = 0 then i else max x.1 i
  monotone' a b hab := by
    dsimp only
    split
    · split
      · exact le_rfl
      · exact le_max_right _ _
    · rename_i ha
      have hb : b.2 ≠ 0 := fun h => ha (le_antisymm (hab.2.trans h.le) (Fin.zero_le _))
      rw [ite_eq_right hb]
      exact max_le_max hab.1 le_rfl

/-- Reset the vertical simplex to its vertex `i`, viewed as a vertex of the horn. -/
def hornReset : (Δ[n + 1] : SSet.{u}) ⟶ (Λ[n + 1, i] : SSet.{u}) :=
  Subcomplex.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    rw [mem_horn_iff_notMem_range]
    exact ⟨i.succAbove 0, Fin.succAbove_ne i 0, fun ⟨k, hk⟩ => Fin.succAbove_ne i 0 hk.symm⟩)

@[reassoc]
theorem hornReset_ι :
    hornReset.{u} n i ≫ (Λ[n + 1, i]).ι = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  exact Subcomplex.lift_ι _ _

@[simp]
theorem hornReset_app_apply {d : ℕ} (x : (Δ[n + 1] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    ((hornReset n i).app (op ⦋d⦌) x).val k = i := by
  rfl

/-- At interval vertex `0` this map is the identity. At vertex `1` it clamps below at `i`. -/
def simplexHornHomotopyH : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] :=
  rightHornPrismClamp n i

/-- At interval vertex `0` this map is constant at `i`. At vertex `1` it clamps below at `i`. -/
def simplexHornHomotopyK : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app m := ↾fun x => stdSimplex.objMk
    ((fromIndex n i).comp ((stdSimplex.asOrderHom x.1).prod (stdSimplex.asOrderHom x.2)))
  naturality := by intros; rfl

@[simp]
theorem simplexHornHomotopyH_app_apply {d : ℕ}
    (x : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) _⦋d⦌) (k : Fin (d + 1)) :
    (simplexHornHomotopyH n i).app (op ⦋d⦌) x k =
      if x.2 k = 0 then x.1 k else max (x.1 k) i := by
  exact rightHornPrismClamp_app_apply n i x k

@[simp]
theorem simplexHornHomotopyK_app_apply {d : ℕ}
    (x : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) _⦋d⦌) (k : Fin (d + 1)) :
    (simplexHornHomotopyK n i).app (op ⦋d⦌) x k =
      if x.2 k = 0 then i else max (x.1 k) i := by
  rfl

private theorem horn_preserved {d : ℕ} {x y : (Δ[n + 1] : SSet.{u}) _⦋d⦌}
    (hx : x ∈ (Λ[n + 1, i]).obj (op ⦋d⦌)) (h : ∀ k, y k = x k ∨ y k = i) :
    y ∈ (Λ[n + 1, i]).obj (op ⦋d⦌) := by
  rw [mem_horn_iff_notMem_range] at hx ⊢
  obtain ⟨j, hji, hj⟩ := hx
  refine ⟨j, hji, fun ⟨k, hk⟩ => ?_⟩
  rcases h k with hy | hy
  · exact hj ⟨k, hy.symm.trans hk⟩
  · exact hji (hk.symm.trans hy)

/-- Restrict `simplexHornHomotopyH` to the horn at all interval simplices. -/
def hornHomotopyH : (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ (Λ[n + 1, i] : SSet.{u}) :=
  Subcomplex.lift (((Λ[n + 1, i]).ι ▷ Δ[1]) ≫ simplexHornHomotopyH n i) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
    refine horn_preserved n i x.property (fun k => ?_)
    change (simplexHornHomotopyH n i).app (op ⦋d⦌) (x.val, t) k = x.val k ∨
      (simplexHornHomotopyH n i).app (op ⦋d⦌) (x.val, t) k = i
    rw [simplexHornHomotopyH_app_apply n i (x.val, t) k]
    split
    · exact Or.inl rfl
    · exact max_choice _ _)

/-- Restrict `simplexHornHomotopyK` to the horn at all interval simplices. -/
def hornHomotopyK : (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ (Λ[n + 1, i] : SSet.{u}) :=
  Subcomplex.lift (((Λ[n + 1, i]).ι ▷ Δ[1]) ≫ simplexHornHomotopyK n i) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
    refine horn_preserved n i x.property (fun k => ?_)
    change (simplexHornHomotopyK n i).app (op ⦋d⦌) (x.val, t) k = x.val k ∨
      (simplexHornHomotopyK n i).app (op ⦋d⦌) (x.val, t) k = i
    rw [simplexHornHomotopyK_app_apply n i (x.val, t) k]
    split
    · exact Or.inr rfl
    · exact max_choice _ _)

@[reassoc]
theorem hornHomotopyH_ι :
    hornHomotopyH.{u} n i ≫ (Λ[n + 1, i]).ι =
      ((Λ[n + 1, i]).ι ▷ Δ[1]) ≫ simplexHornHomotopyH n i := by
  exact Subcomplex.lift_ι _ _

@[reassoc]
theorem hornHomotopyK_ι :
    hornHomotopyK.{u} n i ≫ (Λ[n + 1, i]).ι =
      ((Λ[n + 1, i]).ι ▷ Δ[1]) ≫ simplexHornHomotopyK n i := by
  exact Subcomplex.lift_ι _ _

@[reassoc]
theorem simplexHornHomotopyH_zero :
    SSet.ι₀ ≫ simplexHornHomotopyH.{u} n i = 𝟙 _ := by
  exact rightHornPrismClamp_lower n i

@[reassoc]
theorem simplexHornHomotopyK_zero :
    SSet.ι₀ ≫ simplexHornHomotopyK.{u} n i = hornReset n i ≫ (Λ[n + 1, i]).ι := by
  rw [hornReset_ι]
  ext ⟨⟨d⟩⟩ : 3
  funext x
  apply stdSimplex.ext
  intro k
  change (simplexHornHomotopyK n i).app (op ⦋d⦌) (SSet.ι₀.app _ x) k = i
  rw [simplexHornHomotopyK_app_apply n i (SSet.ι₀.app _ x) k]
  rfl

@[reassoc]
theorem simplexHornHomotopy_one :
    SSet.ι₁ ≫ simplexHornHomotopyH.{u} n i = SSet.ι₁ ≫ simplexHornHomotopyK n i := by
  ext ⟨⟨d⟩⟩ : 3
  funext x
  apply stdSimplex.ext
  intro k
  change (simplexHornHomotopyH n i).app (op ⦋d⦌) (SSet.ι₁.app _ x) k =
    (simplexHornHomotopyK n i).app (op ⦋d⦌) (SSet.ι₁.app _ x) k
  rw [simplexHornHomotopyH_app_apply n i (SSet.ι₁.app _ x) k,
    simplexHornHomotopyK_app_apply n i (SSet.ι₁.app _ x) k]
  rfl

@[reassoc]
theorem hornHomotopyH_zero : SSet.ι₀ ≫ hornHomotopyH.{u} n i = 𝟙 _ := by
  rw [← cancel_mono (Λ[n + 1, i]).ι, Category.assoc, hornHomotopyH_ι,
    SSet.ι₀_comp_assoc, simplexHornHomotopyH_zero, Category.id_comp, Category.comp_id]

@[reassoc]
theorem hornHomotopyK_zero : SSet.ι₀ ≫ hornHomotopyK.{u} n i = (Λ[n + 1, i]).ι ≫ hornReset n i := by
  rw [← cancel_mono (Λ[n + 1, i]).ι, Category.assoc, hornHomotopyK_ι,
    SSet.ι₀_comp_assoc, simplexHornHomotopyK_zero, Category.assoc]

@[reassoc]
theorem hornHomotopy_one :
    SSet.ι₁ ≫ hornHomotopyH.{u} n i = SSet.ι₁ ≫ hornHomotopyK n i := by
  rw [← cancel_mono (Λ[n + 1, i]).ι]
  simp only [Category.assoc, hornHomotopyH_ι, hornHomotopyK_ι, SSet.ι₁_comp_assoc,
    simplexHornHomotopy_one]

end RzkBridge
