import RzkBridge.DecodedInterval

open CategoryTheory Semantics RzkBridge
open RzkBridge.HorizontalEnds RzkBridge.DecodedInterval

noncomputable section

private noncomputable abbrev stack := OrdinalHierarchy.standard.{0} 3

example : Extension stack false false := constant stack false
example : Extension stack true true := constant stack true

example : IsEmpty (Extension stack false true) :=
  ⟨fun z => Bool.false_ne_true ((section_iff stack _ _).mp ⟨z⟩)⟩

example : IsEmpty (Extension stack true false) :=
  ⟨fun z => Bool.false_ne_true ((section_iff stack _ _).mp ⟨z⟩).symm⟩

example (u : Bool) :
    ends ≫ (underlying stack u u (constant stack u)).val = (boundary stack u u).val :=
  underlying_boundary stack _ _ _

example (u v : Bool) (z : Section (ordinalSplit _) ((restricted stack u v).reindex (𝟙 H))) :
    u = v :=
  after_substitution stack u v (𝟙 H) (restricted stack u v)
    (compare_of_subst stack u v (𝟙 H) (restrictedCode stack u v) (by
      apply stack.decode_injective
      rw [stack.decode_subst, RealizedTable.reindex_id])) z
