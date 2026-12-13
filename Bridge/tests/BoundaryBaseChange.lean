import RzkBridge.BoundaryBaseChange

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev S := discrete.obj PUnit
private abbrev Γ := discrete.obj Bool
private abbrev E := discrete.obj (Bool × Bool)
private abbrev zero : Degree := Opposite.op (SimplexCategory.mk 0)

private def truePoint : PUnit ⟶ Bool := ↾fun _ => true
private def falsePoint : PUnit ⟶ Bool := ↾fun _ => false
private def swap : Bool ⟶ Bool := ↾Bool.not
private def first : Bool × Bool ⟶ Bool := ↾Prod.fst
private def swapFirst : Bool × Bool ⟶ Bool × Bool := ↾fun p => (!p.1, p.2)

private def j : S ⟶ Γ := discrete.map truePoint
private def j' : S ⟶ Γ := discrete.map falsePoint
private def k : S ⟶ S := discrete.map (𝟙 PUnit)
private def σ : Γ ⟶ Γ := discrete.map swap
private def q : E ⟶ Γ := discrete.map first
private def e : E ⟶ E := discrete.map swapFirst

private instance : IsSplitMono j :=
  IsSplitMono.mk' ⟨discrete.map (↾fun _ => PUnit.unit), rfl⟩

private theorem face : IsPullback k j' j σ := by
  have square : IsPullback (𝟙 PUnit) falsePoint truePoint swap := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl, fun a b _ => Subsingleton.elim a b, ?_⟩
    intro a b h
    cases b with
    | false => exact ⟨a, rfl, rfl⟩
    | true => exact Bool.noConfusion h
  exact square.map discrete

private theorem ambient : IsPullback e q q σ := by
  have square : IsPullback swapFirst first first swap := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl, ?_, ?_⟩
    · intro a b h
      have second := congrArg (fun p : Bool × Bool => p.2) h.1
      exact Prod.ext h.2 second
    · intro a b h
      exact ⟨(b, a.2), Prod.ext h.symm rfl, rfl⟩
  exact square.map discrete

private def boundary : TypedBoundary j q :=
  ⟨discrete.map (↾fun _ => (true, false)), rfl⟩

private def wrong : TypedBoundary j' q :=
  ⟨discrete.map (↾fun _ => (false, true)), rfl⟩

private noncomputable abbrev pulled := boundary.pull face ambient

-- The prescription at true becomes the prescription (false, false) at false.
example : pulled.val = discrete.map (↾fun _ => (false, false)) := by
  apply ambient.hom_ext
  · exact boundary.pull_val face ambient
  · exact pulled.over

example : ∃ d : pulled.total ⟶ boundary.total,
    d ≫ boundary.forget = pulled.forget ≫ e :=
  ⟨boundary.pullMap face ambient, (boundary.pull_forget_cartesian face ambient).w⟩

private noncomputable def fiberAtFalse :
    Fiber pulled.proj (m := zero) (n := zero) false ≃
      Fiber boundary.proj (m := zero) (n := zero) true :=
  fiberEquiv (boundary.pull_cartesian face ambient) false

-- The actual constrained fiber over false is inhabited and has one element.
example : Nonempty (Fiber pulled.proj (m := zero) (n := zero) false) ∧
    Subsingleton (Fiber pulled.proj (m := zero) (n := zero) false) := by
  let atTrue := fiberEquiv boundary.cartesian (m := zero) (n := zero) PUnit.unit
  let atFalse := atTrue.trans fiberAtFalse.symm
  let point : Fiber (𝟙 S) (m := zero) (n := zero) PUnit.unit := ⟨PUnit.unit, rfl⟩
  refine ⟨⟨atFalse point⟩, ⟨fun x y => ?_⟩⟩
  apply atFalse.symm.injective
  exact Subtype.ext (Subsingleton.elim (α := PUnit) _ _)

-- The other label at false gives a typed prescription that cannot be compared.
example : ¬ ∃ d : wrong.total ⟶ boundary.total,
    d ≫ boundary.forget = wrong.forget ≫ e := by
  rintro ⟨d, hd⟩
  have h := boundary.value_of_comparison face ambient wrong d hd
  have label := congrArg (fun f : S ⟶ E => ((f.app zero).app zero PUnit.unit).2) h
  exact Bool.noConfusion label
