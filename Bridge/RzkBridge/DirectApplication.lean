import RzkBridge.OrdinalFunctions
import RzkBridge.LocalInterpretation
import RzkBridge.PointedDomain
import RzkCore.Verify

/-!
# Evaluating a dependent lambda over a pointed domain

A target family and a body over the domain are pulled back along the
lifted map. The domain variable is read from the telescope. The raw
application specializes the actual section of the dependent product.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct

universe u
noncomputable section

namespace Application

variable {μ : Cardinal.{u}} {B D E : BisimplicialSet.{u}}
    (hμ : μ.IsInaccessible) (X : RealizedTable μ μ B)
    (Y : RealizedTable μ μ X.display.total)
    (d : Section (ordinalSplit μ) Y)

abbrev lift (σ : D ⟶ B) := ((ordinalComprehension μ).square σ X).map

abbrev function (hμ : μ.IsInaccessible) (σ : D ⟶ B) :=
  (ordinalDependentProducts hμ).form (X.reindex σ) (Y.reindex (lift X σ))

def lam (hμ : μ.IsInaccessible) (d : Section (ordinalSplit μ) Y) (σ : D ⟶ B) :
    Section (ordinalSplit μ) (function X Y hμ σ) :=
  (ordinalDependentProducts hμ).intro ((ordinalComprehension μ).reindex (lift X σ) d)

variable (σ : D ⟶ B) (a : Section (ordinalSplit μ) (X.reindex σ))

abbrev argument := ((ordinalComprehension μ).pair σ X a).val

abbrev result := Y.reindex (argument X σ a)

def output (d : Section (ordinalSplit μ) Y) :
    Section (ordinalSplit μ) (result X Y σ a) :=
  (ordinalComprehension μ).reindex (argument X σ a) d

theorem beta :
    (ordinalDependentProducts hμ).apply (lam X Y hμ d σ) a = output X Y σ a d := by
  unfold lam output
  exact ((ordinalDependentProducts hμ).beta
    ((ordinalComprehension μ).reindex (lift X σ) d) a).trans
    ((ordinalComprehension μ).reindex_comp (lift X σ) a.val d).symm

theorem argument_natural (g : E ⟶ D) :
    g ≫ argument X σ a =
      argument X (g ≫ σ) (((ordinalComprehension μ).reindex g a).transport (X.reindex_comp σ g).symm) :=
  (ordinalComprehension μ).pair_precomp σ g X a

theorem result_natural (g : E ⟶ D) :
    (result X Y σ a).reindex g =
      result X Y (g ≫ σ) (((ordinalComprehension μ).reindex g a).transport (X.reindex_comp σ g).symm) := by
  unfold result
  rw [← RealizedTable.reindex_comp, argument_natural]

theorem output_natural (g : E ⟶ D) :
    ((ordinalComprehension μ).reindex g (output X Y σ a d)).transport
      (result_natural X Y σ a g) =
      output X Y (g ≫ σ) (((ordinalComprehension μ).reindex g a).transport (X.reindex_comp σ g).symm) d := by
  have eq {f p : E ⟶ X.display.total} (e : f = p) :
      ((ordinalComprehension μ).reindex f d).transport (congrArg Y.reindex e) =
        (ordinalComprehension μ).reindex p d := by cases e; rfl
  have h := (ordinalComprehension μ).reindex_comp (argument X σ a) g d
  unfold output
  rw [← h, Section.transport_trans]
  exact eq (argument_natural X σ a g)

end Application

/-! Raw control: given a pair of a type and an element, return its second projection. -/
namespace PointedSyntax

abbrev L := Verify.limits
def U : Expr := .univ .zero
def A : Expr := .sigma U (.var 0)
def z : Expr := .var 0
def B : Expr := .fst z
def d : Expr := .snd z
def f : Expr := .lam A d
def applied : Expr := .app f z
def empty : Context := ⟨[], [], []⟩
def Γ := empty.withTerm A
abbrev one : Level := .succ .zero
abbrev level : Level := .max one .zero

theorem zero : L.Allows .zero := ⟨trivial, by decide⟩
theorem allowed : L.Allows one := ⟨trivial, by decide⟩

theorem domain {c : Context} (h : CheckedContext L c) : Derivable L (.isType c A level) := by
  have u : Derivable L (.isType c U one) := .univForm h allowed
  have b : CheckedContext L (c.withTerm U) := .extendContext h u rfl
  exact .sigmaForm u (.typeOfMember (.var (A := U) (i := 0) b rfl) zero) ⟨⟨trivial, trivial⟩, by decide⟩

theorem extend {c : Context} (h : CheckedContext L c) : CheckedContext L (c.withTerm A) :=
  .extendContext h (domain h) rfl

theorem point {c : Context} (h : CheckedContext L c) :
    Derivable L (.hasType (c.withTerm A) z A) :=
  .var (A := A) (i := 0) (extend h) rfl

theorem family {c : Context} (h : CheckedContext L c) :
    Derivable L (.isType (c.withTerm A) B .zero) :=
  .typeOfMember (.sigmaFst (A := U) (B := .var 0) (point h)) zero

theorem second {c : Context} (h : CheckedContext L c) :
    Derivable L (.hasType (c.withTerm A) d B) :=
  .sigmaSnd (A := U) (B := .var 0) (point h)

theorem lam {c : Context} (h : CheckedContext L c) : Derivable L (.hasType c f (.pi A B)) :=
  .piLam (domain h) (family h) (second h)

theorem base : CheckedContext L empty := .boundedContext rfl .nil

theorem application : Derivable L (.hasType Γ applied B) :=
  .piApp (A := A) (B := B) (lam (extend base)) (point base)

theorem computation : Derivable L (.convTerm Γ applied d B) :=
  .piBeta (A := A) (B := B) (body := d) (domain (extend base))
    (family (extend base)) (second (extend base)) (point base) rfl

end PointedSyntax
open PointedSyntax

namespace Application

variable {μ : Cardinal.{u}} {C : BisimplicialSet.{u}}
    (hμ : μ.IsInaccessible) (X : RealizedTable μ μ C)
    (Y : RealizedTable μ μ X.display.total)
    (d' : Section (ordinalSplit μ) Y)
    (G : Tel μ) (σ : G.1 ⟶ C)

def read (i : ℕ) : Option (Section (ordinalSplit μ) (X.reindex σ)) :=
  (G.2.lookup (ordinalComprehension μ) i).bind (check (X.reindex σ))

def ty : Expr → Option (RealizedTable μ μ G.1)
  | .fst (.var i) => (read X G σ i).map (result X Y σ)
  | .sigma (.univ .zero) (.var 0) => some (X.reindex σ)
  | .pi a b => if a = A ∧ b = B then some (function X Y hμ σ) else none
  | _ => none

def abstraction (e : Expr) : Option (Section (ordinalSplit μ) (function X Y hμ σ)) :=
  if e = f then some (lam X Y hμ d' σ) else none

def term (T : RealizedTable μ μ G.1) : Expr → Option (Section (ordinalSplit μ) T)
  | .snd (.var i) => (read X G σ i).bind fun a =>
    check T ⟨result X Y σ a, output X Y σ a d'⟩
  | e@(.lam ..) => (abstraction hμ X Y d' G σ e).bind fun t =>
    check T ⟨function X Y hμ σ, t⟩
  | .app e (.var i) => (abstraction hμ X Y d' G σ e).bind fun t =>
    (read X G σ i).bind fun a =>
      check T ⟨result X Y σ a, (ordinalDependentProducts hμ).apply t a⟩
  | _ => none

def ops : LocalOps G := ⟨ty hμ X Y G σ, term hμ X Y d' G σ, fun _ _ _ => none⟩

variable {G σ} {i : ℕ} {a : Section (ordinalSplit μ) (X.reindex σ)}

theorem read_at
    (e : G.2.lookup (ordinalComprehension μ) i = some ⟨X.reindex σ, a⟩) :
    read X G σ i = some a := by
  rw [read, e, Option.bind_some]
  exact check_ok a

theorem type_at (e : read X G σ i = some a) :
    (ops hμ X Y d' G σ).ty (.fst (.var i)) = some (result X Y σ a) := by
  change ty hμ X Y G σ (.fst (.var i)) = _
  rw [ty, e, Option.map_some]

theorem snd_at (e : read X G σ i = some a) :
    (ops hμ X Y d' G σ).term (result X Y σ a) (.snd (.var i)) = some (output X Y σ a d') := by
  change term hμ X Y d' G σ (result X Y σ a) (.snd (.var i)) = _
  rw [term, e, Option.bind_some, check_ok]

theorem app_at (e : read X G σ i = some a) :
    (ops hμ X Y d' G σ).term (result X Y σ a) (.app f (.var i)) = some (output X Y σ a d') := by
  change term hμ X Y d' G σ (result X Y σ a) (.app f (.var i)) = _
  rw [term, abstraction, ite_eq_left rfl, Option.bind_some, e, Option.bind_some,
    beta, check_ok]

end Application

namespace Application

variable {μ : Cardinal.{u}} {C : BisimplicialSet.{u}}
    (hμ : μ.IsInaccessible) (X : RealizedTable μ μ C)
    (Y : RealizedTable μ μ X.display.total)
    (d' : Section (ordinalSplit μ) Y)
    {G : Tel μ} {σ : G.1 ⟶ C} {ctx : Context} {P : Program μ}

theorem apply_valid (K : OrdinalHierarchy μ 3)
    (h : Selected L P ctx (ops hμ X Y d' G σ))
    (a : Section (ordinalSplit μ) (X.reindex σ))
    (e : read X G σ 0 = some a) :
    (interpret L K P).Valid (.hasType ctx applied B) ∧
      (interpret L K P).Valid (.convTerm ctx applied d B) := by
  have t := type_at hμ X Y d' e
  have v := app_at hμ X Y d' e
  have w := snd_at hμ X Y d' e
  let b := output X Y σ a d'
  exact ⟨h.typed (L := L) (H := K) (G := G) (X := result X Y σ a)
    (A := B) (t := applied) b t trivial v,
    h.conversion (L := L) (H := K) (G := G) (X := result X Y σ a)
      (A := B) (t := applied) (u := d) b b t trivial trivial v w rfl⟩

theorem lam_valid (K : OrdinalHierarchy μ 3)
    (h : Selected L P ctx (ops hμ X Y d' G σ)) :
    (interpret L K P).Valid (.hasType ctx f (.pi A B)) := by
  have t : ty hμ X Y G σ (.pi A B) = some (function X Y hμ σ) := by simp [ty]
  have v : term hμ X Y d' G σ (function X Y hμ σ) f = some (lam X Y hμ d' σ) := by
    unfold f
    rw [term, abstraction, ite_eq_left (show Expr.lam A d = f from rfl), Option.bind_some, check_ok]
  exact h.typed (L := L) (H := K) (G := G) (X := function X Y hμ σ)
    (A := .pi A B) (t := f) (lam X Y hμ d' σ) t trivial v

/-- The actual generic pair fills the newest slot. -/
def opened : Tel μ := ⟨X.display.total,
  (InterpretedTelescope.base (M := ordinalSplit μ) C).extend X⟩

abbrev drop := X.display.proj

theorem read_generic :
    read X (opened X) (drop X) 0 = some ((ordinalComprehension μ).generic X) :=
  read_at X (G := opened X) (σ := drop X) (i := 0)
    (a := (ordinalComprehension μ).generic X) rfl

theorem result_generic :
    result X Y (drop X) ((ordinalComprehension μ).generic X) = Y := by
  have eq : argument X (drop X) ((ordinalComprehension μ).generic X) = 𝟙 _ :=
    (ordinalComprehension μ).pair_generic X
  rw [result, eq, RealizedTable.reindex_id]

theorem output_generic :
    (output X Y (drop X) ((ordinalComprehension μ).generic X) d').transport
      (result_generic X Y) = d' := by
  have eq : argument X (drop X) ((ordinalComprehension μ).generic X) = 𝟙 _ :=
    (ordinalComprehension μ).pair_generic X
  have aux {f : X.display.total ⟶ X.display.total} (e : f = 𝟙 _)
      (t : Y.reindex f = Y) :
      ((ordinalComprehension μ).reindex f d').transport t = d' := by
    subst f
    exact (ordinalComprehension μ).reindex_id d'
  exact aux eq (result_generic X Y)

end Application

namespace Application

variable {μ : Cardinal.{u}} {C : BisimplicialSet.{u}}
    (hμ : μ.IsInaccessible) (X : RealizedTable μ μ C)
    (Y : RealizedTable μ μ X.display.total)
    (d' : Section (ordinalSplit μ) Y)

/-- A single open context. No interpretation of arbitrary extended contexts is assumed. -/
def program : Program μ := fun ctx =>
  if ctx = Γ then some ⟨_, ops hμ X Y d' (opened X) (drop X)⟩ else none

theorem selected :
    Selected L (program hμ X Y d') Γ (ops hμ X Y d' (opened X) (drop X)) :=
  ⟨by simp [program], PointedSyntax.extend base, rfl⟩

abbrev generic := (ordinalComprehension μ).generic X

theorem entered (K : OrdinalHierarchy μ 3) :
    (interpret L K (program hμ X Y d')).Valid (.hasType Γ z A) := by
  have h := selected hμ X Y d'
  exact h.var (L := L) (H := K) (G := opened X) (A := A) (X := X.reindex (drop X))
    (i := 0) (generic X) rfl rfl

theorem application_and_beta (K : OrdinalHierarchy μ 3) :
    (interpret L K (program hμ X Y d')).Valid (.hasType Γ applied B) ∧
    (interpret L K (program hμ X Y d')).Valid (.convTerm Γ applied d B) :=
  apply_valid hμ X Y d' (G := opened X) (σ := drop X) K (selected hμ X Y d')
    (generic X) (read_generic X)

/-- The evaluator computes the family on the generic domain, strictly. -/
theorem raw_type (K : OrdinalHierarchy μ 3) :
    (interpret L K (program hμ X Y d')).interpType Γ (opened X) B = some Y :=
  ((selected hμ X Y d').type (L := L) (H := K) (G := opened X) B).trans
    ((type_at hμ X Y d' (read_generic X)).trans (congrArg some (result_generic X Y)))

private theorem retarget {D : BisimplicialSet.{u}}
    {S T : RealizedTable μ μ D} (e : S = T)
    (run : (A : RealizedTable μ μ D) → Option (Section (ordinalSplit μ) A))
    {a : Section (ordinalSplit μ) S} (h : run S = some a) :
    run T = some (a.transport e) := by
  subst T
  exact h

theorem raw_application (K : OrdinalHierarchy μ 3) :
    (interpret L K (program hμ X Y d')).interpOtherTerm Γ (opened X) Y applied = some d' := by
  have r := retarget (result_generic X Y)
    (fun T => (ops hμ X Y d' (opened X) (drop X)).term T applied)
    (app_at hμ X Y d' (read_generic X))
  exact ((selected hμ X Y d').term (L := L) (H := K) (G := opened X) Y applied).trans
    (r.trans (congrArg some (output_generic X Y d')))

/-- The other projection cannot be silently used as this body. -/
theorem reject_first (K : OrdinalHierarchy μ 3) :
    ¬ (interpret L K (program hμ X Y d')).Valid
      (.hasType Γ (.app (.lam A B) z) B) := by
  have h := selected hμ X Y d'
  refine h.reject (L := L) (H := K) (G := opened X) (X := Y)
    (A := B) (t := .app (.lam A B) z)
    (((h.type (L := L) (H := K) (G := opened X) B).symm).trans (raw_type hμ X Y d' K))
    trivial ?_
  change term hμ X Y d' (opened X) (drop X) Y (.app (.lam A B) (.var 0)) = none
  simp [term, abstraction, f, B, d]

end Application

/-! ## The actual first and second projections of a pointed type -/

namespace Pointed

open PointedDomain

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
    (C : BisimplicialSet.{0})

abbrev model := interpret L K
  (Application.program hμ (X K hμ C) (Y K hμ C) (body K hμ C))

theorem variable_valid : (model K hμ C).Valid (.hasType Γ z A) :=
  Application.entered hμ (X K hμ C) (Y K hμ C) (body K hμ C) K

theorem abstraction_valid : (model K hμ C).Valid (.hasType Γ f (.pi A B)) :=
  Application.lam_valid hμ (X K hμ C) (Y K hμ C) (body K hμ C)
    (G := Application.opened (X K hμ C)) (σ := Application.drop (X K hμ C))
    K (Application.selected hμ (X K hμ C) (Y K hμ C) (body K hμ C))

theorem pair_valid :
    (Derivable L (.hasType Γ applied B) ∧ (model K hμ C).Valid (.hasType Γ applied B)) ∧
    (Derivable L (.convTerm Γ applied d B) ∧ (model K hμ C).Valid (.convTerm Γ applied d B)) := by
  have h := Application.application_and_beta hμ (X K hμ C) (Y K hμ C) (body K hμ C) K
  exact ⟨⟨application, h.1⟩, computation, h.2⟩

abbrev telescope := Application.opened (X K hμ C)

theorem motive :
    (model K hμ C).interpType Γ (telescope K hμ C) B = some (Y K hμ C) :=
  Application.raw_type hμ (X K hμ C) (Y K hμ C) (body K hμ C) K

theorem formed : (model K hμ C).Valid (.isType Γ B .zero) := by
  have h := Application.selected hμ (X K hμ C) (Y K hμ C) (body K hμ C)
  exact h.formed (L := L) (H := K) (G := telescope K hμ C)
    (A := B) (X := Y K hμ C) zero
    (((h.type (L := L) (H := K) (G := telescope K hμ C) B).symm).trans (motive K hμ C))
    (ordinalDecode_small (K.le 0) ((K.family 0).sections _ (firstCode K hμ C)))

theorem evaluate :
    (model K hμ C).interpOtherTerm Γ (telescope K hμ C) (Y K hμ C) applied =
      some (body K hμ C) :=
  Application.raw_application hμ (X K hμ C) (Y K hμ C) (body K hμ C) K

/-- Reading the actual result at a pointed argument recovers the given element. -/
theorem evaluate_at {c : K.Code C 0} (t : Section (ordinalSplit μ) (K.decode 0 c))
    {s : Section (ordinalSplit μ) (Y K hμ C)}
    (h : (model K hμ C).interpOtherTerm Γ (telescope K hμ C) (Y K hμ C) applied = some s) :
    ((ordinalComprehension μ).reindex (argument K hμ c t).val s).transport
      (motive_argument K hμ c t) = t := by
  rw [Option.some.inj (h.symm.trans (evaluate K hμ C))]
  exact body_argument K hμ c t

theorem nonconstant {T : RealizedTable μ μ (telescope K hμ pointContext).1}
    (h : (model K hμ pointContext).interpType Γ (telescope K hμ pointContext) B = some T) :
    T.reindex (unitArgument K hμ).val ≠ T.reindex (boolArgument K hμ).val := by
  rw [Option.some.inj (h.symm.trans (motive K hμ pointContext))]
  exact motive_ne K hμ

end Pointed

end
end RzkBridge.Direct
