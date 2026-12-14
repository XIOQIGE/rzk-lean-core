import RzkBridge.DirectApplication

open CategoryTheory Semantics RzkCore RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.PointedSyntax
open RzkBridge.PointedDomain

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

local notation "I" => Direct.Pointed.model K hμ pointContext

example : (I).Valid (.hasType Γ z A) :=
  Direct.Pointed.variable_valid K hμ _

example : (I).Valid (.isType Γ B .zero) :=
  Direct.Pointed.formed K hμ _

example : (I).Valid (.hasType Γ f (.pi A B)) :=
  Direct.Pointed.abstraction_valid K hμ _

example : Derivable L (.hasType Γ applied B) ∧ (I).Valid (.hasType Γ applied B) :=
  (Direct.Pointed.pair_valid K hμ pointContext).1

example : Derivable L (.convTerm Γ applied d B) ∧ (I).Valid (.convTerm Γ applied d B) :=
  (Direct.Pointed.pair_valid K hμ pointContext).2

example : ¬ (I).Valid (.hasType Γ (.app (.lam A B) z) B) :=
  Application.reject_first hμ (X K hμ pointContext) (Y K hμ pointContext)
    (body K hμ pointContext) K

example : (Y K hμ pointContext).reindex (unitArgument K hμ).val ≠
    (Y K hμ pointContext).reindex (boolArgument K hμ).val :=
  Direct.Pointed.nonconstant K hμ (Direct.Pointed.motive K hμ pointContext)

example : ((ordinalComprehension μ).reindex (unitArgument K hμ).val (body K hμ pointContext)).transport
    (motive_argument K hμ (K.unitName pointContext) (unitValue K pointContext)) =
    unitValue K pointContext :=
  Direct.Pointed.evaluate_at K hμ pointContext (unitValue K pointContext)
    (Direct.Pointed.evaluate K hμ pointContext)

example (b : Bool) :
    let c := SelectedBool.code K 0 pointContext
    let t := SelectedBool.value K 0 pointContext b
    ((ordinalComprehension μ).reindex (argument K hμ c t).val (body K hμ pointContext)).transport
      (motive_argument K hμ c t) = t :=
  Direct.Pointed.evaluate_at K hμ pointContext (SelectedBool.value K 0 pointContext b)
    (Direct.Pointed.evaluate K hμ pointContext)

end
