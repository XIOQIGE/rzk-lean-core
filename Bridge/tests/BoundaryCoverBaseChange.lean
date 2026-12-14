import RzkBridge.BoundaryCoverBaseChange

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.TypedBoundary
open RzkBridge.SmallReedyDisplay

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev U := discrete.obj (Fin 3)
private abbrev E := discrete.obj (Fin 3 × Bool)
private abbrev Piece := discrete.obj Bool
private abbrev W := discrete.obj PUnit
private abbrev zero : Degree := Opposite.op (SimplexCategory.mk 0)

-- Two proper pieces, with one common point.
private def leftPoint : Bool ⟶ Fin 3 := ↾fun b => if b then 1 else 0
private def rightPoint : Bool ⟶ Fin 3 := ↾fun b => if b then 2 else 0
private def commonPoint : PUnit ⟶ Bool := ↾fun _ => false
private def l : Piece ⟶ U := discrete.map leftPoint
private def r : Piece ⟶ U := discrete.map rightPoint
private def overlap : W ⟶ Piece := discrete.map commonPoint
private def q : E ⟶ U := discrete.map (↾Prod.fst)

private instance : Mono leftPoint := (mono_iff_injective _).mpr (by
  intro a b
  cases a <;> cases b <;> decide)

private instance : Mono rightPoint := (mono_iff_injective _).mpr (by
  intro a b
  cases a <;> cases b <;> decide)

private instance : Mono l := by unfold l; infer_instance
private instance : Mono r := by unfold r; infer_instance

private theorem meet : IsPullback overlap overlap l r := by
  have square : IsPullback commonPoint commonPoint leftPoint rightPoint := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl, fun a b _ => Subsingleton.elim a b, ?_⟩
    intro a b h
    cases a <;> cases b
    · exact ⟨PUnit.unit, rfl, rfl⟩
    all_goals
      revert h
      decide
  exact square.map discrete

private theorem cover : Covers l r := by
  intro m n x
  change Fin 3 at x
  fin_cases x
  · exact Or.inl ⟨⟨false, rfl⟩⟩
  · exact Or.inl ⟨⟨true, rfl⟩⟩
  · exact Or.inr ⟨⟨true, rfl⟩⟩

private def a : TypedBoundary (l ≫ 𝟙 U) q :=
  ⟨discrete.map (↾fun b => (leftPoint b, b)), rfl⟩

private def b : TypedBoundary (r ≫ 𝟙 U) q :=
  ⟨discrete.map (↾fun b => (rightPoint b, false)), rfl⟩

private theorem matched : overlap ≫ a.val = overlap ≫ b.val := rfl

-- Pull along the transposition of the two private points and apply it to the display.
private def swapEquiv : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
private def swap : U ⟶ U := discrete.map swapEquiv.toIso.hom
private def swapDisplay : E ⟶ E :=
  discrete.map (Equiv.prodCongr swapEquiv (Equiv.refl Bool)).toIso.hom

private instance : IsIso swap := by unfold swap; infer_instance
private instance : IsIso swapDisplay := by unfold swapDisplay; infer_instance

private theorem leftSquare : IsPullback (𝟙 Piece) r l swap := by
  apply IsPullback.of_horiz_isIso
  refine ⟨?_⟩
  rw [Category.id_comp]
  ext m n x
  change leftPoint x = swapEquiv (rightPoint x)
  cases (x : Bool) <;> decide

private theorem rightSquare : IsPullback (𝟙 Piece) l r swap := by
  apply IsPullback.of_horiz_isIso
  refine ⟨?_⟩
  rw [Category.id_comp]
  ext m n x
  change rightPoint x = swapEquiv (leftPoint x)
  cases (x : Bool) <;> decide

private theorem face : IsPullback swap (𝟙 U) (𝟙 U) swap := IsPullback.of_id_snd

private theorem ambient : IsPullback swapDisplay q q swap := IsPullback.of_horiz_isIso ⟨rfl⟩

private noncomputable abbrev pulled :=
  glueOfPulls leftSquare rightSquare meet meet.flip face ambient a b matched cover

-- The old value true at point 1 moves to point 2.
private theorem pulled_label : ((pulled.val.app zero).app zero (2 : Fin 3)).2 = true := by
  let a₁ := a.pull (leftSquare.paste_vert face) ambient
  have locally : r ≫ pulled.val = a₁.val := glue_left ..
  have ha := a.pull_val (leftSquare.paste_vert face) ambient
  have hp := congrArg (fun d : Piece ⟶ E => ((d.app zero).app zero true).2) locally
  have hq := congrArg (fun d : Piece ⟶ E => ((d.app zero).app zero true).2) ha
  exact hp.trans hq

private noncomputable abbrev pulledSection : Over pulled.proj (𝟙 U) :=
  ⟨pulled.boundary, pulled.cartesian.w.trans (Category.id_comp _)⟩

-- The ambient section obtained from the actual restricted section has both old prescriptions.
example :
    let square := gluePullMap_cartesian leftSquare rightSquare meet meet.flip face ambient a b matched cover
    let z := (coveredSections meet cover a b matched _
      (sectionsOfPullback square (𝟙 U) pulledSection)).val
    ((z.val.app zero).app zero (2 : Fin 3)).2 = true := by
  intro square z
  have h := coveredSections_baseChange leftSquare rightSquare meet meet.flip face ambient
    a b matched cover (𝟙 U) pulledSection
  have h₀ := congrArg (fun s => ((s.val.val.app zero).app zero (2 : Fin 3)).2) h
  change ((z.val.app zero).app zero (2 : Fin 3)).2 = _ at h₀
  rw [h₀]
  change ((((pulled.boundary ≫ pulled.forget) ≫ swapDisplay).app zero).app zero (2 : Fin 3)).2 =
    true
  rw [pulled.boundary_forget]
  exact pulled_label

-- Evaluate the square on the actual section of the twice-pulled restriction.
private noncomputable abbrev pulledTwice :=
  glueOfPulls rightSquare leftSquare meet.flip meet face ambient
    (a.pull (leftSquare.paste_vert face) ambient) (b.pull (rightSquare.paste_vert face) ambient)
    (pull_match leftSquare rightSquare meet meet.flip face ambient a b matched)
    (cover.pull leftSquare rightSquare)

example :
    let a₁ := a.pull (leftSquare.paste_vert face) ambient
    let b₁ := b.pull (rightSquare.paste_vert face) ambient
    let match₁ := pull_match leftSquare rightSquare meet meet.flip face ambient a b matched
    let cover₁ := cover.pull leftSquare rightSquare
    let z : Over pulledTwice.proj (𝟙 U) :=
      ⟨pulledTwice.boundary, pulledTwice.cartesian.w.trans (Category.id_comp _)⟩
    let first := gluePullMap_cartesian leftSquare rightSquare meet meet.flip face ambient a b matched cover
    let second := gluePullMap_cartesian rightSquare leftSquare meet.flip meet face ambient
      a₁ b₁ match₁ cover₁
    let localSections := coveredSections meet (cover₁.pull rightSquare leftSquare)
      (a₁.pull (rightSquare.paste_vert face) ambient) (b₁.pull (leftSquare.paste_vert face) ambient)
      (pull_match rightSquare leftSquare meet.flip meet face ambient a₁ b₁ match₁) (𝟙 U) z
    ((coveredSections meet cover a b matched _ (sectionsOfPullback (second.paste_horiz first)
      (𝟙 U) z)).val.val) =
      (coveredSectionsAlong face ambient a b leftSquare rightSquare (𝟙 U ≫ swap)
        (coveredSectionsAlong face ambient a₁ b₁ rightSquare leftSquare (𝟙 U) localSections)).val.val := by
  intro a₁ b₁ match₁ cover₁ z first second localSections
  have h := coveredSections_baseChange_comp leftSquare rightSquare meet meet.flip face ambient
    a b matched rightSquare leftSquare meet face ambient cover (𝟙 U) z
  exact congrArg (fun x => x.val.val) h
