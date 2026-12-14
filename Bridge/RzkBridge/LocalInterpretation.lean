import RzkBridge.DirectUniverses

/-!
# A raw partial interpretation from telescopes with local evaluators

Evaluation on a raw context may select a different semantic telescope
for each cube and face context. All judgments over that context share
one selection, with no derivation in the key.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits}

/-- Evaluation operations over a single telescope. -/
structure LocalOps (G : Tel μ) where
  ty : Expr → Option (RealizedTable μ μ G.1)
  term : (T : RealizedTable μ μ G.1) → Expr → Option (Section (ordinalSplit μ) T)
  hom : (S T : RealizedTable μ μ G.1) → Expr → Option (RealizedTable.Hom S T)

abbrev Program (μ : Cardinal.{u}) := Context → Option (Σ G : Tel μ, LocalOps G)

variable (P : Program μ) (H : OrdinalHierarchy μ L.height)

def operations (ctx : Context) (G : Tel μ) : Option (LocalOps G) := by
  classical
  exact (P ctx).bind fun s => if h : s.1 = G then some (h ▸ s.2) else none

def interpret (L : UniverseLimits) (H : OrdinalHierarchy μ L.height) (P : Program μ) :
    PartialInterpretation (ordinary μ) L where
  comprehension := ordinalComprehension μ
  universes := H.decoded _ rfl
  values := H.cumulativeValues
  interpCtx ctx := (P ctx).map Sigma.fst
  interpType ctx G e := (operations P ctx G).bind fun c => c.ty e
  interpOtherTerm ctx G T e := (operations P ctx G).bind fun c => c.term T e
  interpCoercion ctx G S T e := (operations P ctx G).bind fun c => c.hom S T e

variable {P H} {G : Tel μ} {ctx : Context} {c : LocalOps G}

/-- A chart must come from evaluating the given context. -/
structure Selected (L : UniverseLimits) (P : Program μ) (ctx : Context)
    {G : Tel μ} (c : LocalOps G) : Prop where
  found : P ctx = some ⟨G, c⟩
  checked : CheckedContext L ctx
  depth : G.2.depth = ctx.types.length

theorem Selected.operations_eq (h : Selected L P ctx c) :
    operations P ctx G = some c := by
  simp only [operations, h.found, Option.bind_some]
  rfl

theorem Selected.ready (h : Selected L P ctx c) :
    (interpret L H P).ContextReady ctx G :=
  ⟨by change (P ctx).map Sigma.fst = some G; rw [h.found, Option.map_some],
   h.checked, h.depth⟩

theorem Selected.type (h : Selected L P ctx c) (A : Expr) :
    (interpret L H P).interpType ctx G A = c.ty A := by
  change (operations P ctx G).bind (fun a => a.ty A) = _
  rw [h.operations_eq, Option.bind_some]

theorem Selected.term (h : Selected L P ctx c) (T : RealizedTable μ μ G.1) (t : Expr) :
    (interpret L H P).interpOtherTerm ctx G T t = c.term T t := by
  change (operations P ctx G).bind (fun a => a.term T t) = _
  rw [h.operations_eq, Option.bind_some]

theorem Selected.coercion (h : Selected L P ctx c) (S T : RealizedTable μ μ G.1) (t : Expr) :
    (interpret L H P).interpCoercion ctx G S T t = c.hom S T t := by
  change (operations P ctx G).bind (fun a => a.hom S T t) = _
  rw [h.operations_eq, Option.bind_some]

/-- Compare the expected type with the inferred one, transporting only
along actual equality of tables. -/
def check {B : BisimplicialSet.{u}} (T : RealizedTable μ μ B)
    (b : InterpretedTerm (ordinalSplit μ) B) : Option (Section (ordinalSplit μ) T) := by
  classical
  exact if e : b.1 = T then some (b.2.transport e) else none

theorem check_ok {B : BisimplicialSet.{u}} {T : RealizedTable μ μ B}
    (b : Section (ordinalSplit μ) T) : check T ⟨T, b⟩ = some b := by
  simp [check, Section.transport]

def checkHom {B : BisimplicialSet.{u}} {X Y : RealizedTable μ μ B}
    (S T : RealizedTable μ μ B) (f : RealizedTable.Hom X Y) : Option (RealizedTable.Hom S T) := by
  classical
  exact if e : X = S then if w : Y = T then some (e ▸ w ▸ f) else none else none

theorem checkHom_ok {B : BisimplicialSet.{u}} {X Y : RealizedTable μ μ B}
    (f : RealizedTable.Hom X Y) : checkHom X Y f = some f := by
  simp [checkHom]

variable {X Y : RealizedTable μ μ G.1} {A B t u m : Expr} {i : ℕ}

/-- A coercion is a map over the very telescopes and tables selected for the judgment. -/
theorem Selected.subtype (h : Selected L P ctx c) (f : RealizedTable.Hom X Y)
    (x : c.ty A = some X) (y : c.ty B = some Y) (r : c.hom X Y m = some f) :
    (interpret L H P).Valid (.subType ctx A B m) :=
  ⟨G, h.ready, X, Y, (h.type (H := H) A).trans x, (h.type (H := H) B).trans y, f,
    (h.coercion (H := H) X Y m).trans r⟩

theorem Selected.var (h : Selected L P ctx c) (a : Section (ordinalSplit μ) X)
    (x : c.ty A = some X) (r : G.2.lookup (ordinalComprehension μ) i = some ⟨X, a⟩) :
    (interpret L H P).Valid (.hasType ctx (.var i) A) :=
  (interpret L H P).valid_variable h.ready ((h.type (H := H) A).trans x) (a := a) r

def NonVar : Expr → Prop
  | .var _ => False
  | _ => True

theorem Selected.denotes (h : Selected L P ctx c) (a : Section (ordinalSplit μ) X)
    (n : NonVar t) (r : c.term X t = some a) :
    (interpret L H P).TermDenotes ctx G X t a := by
  have e := (h.term (H := H) X t).trans r
  cases t <;> first | exact e | exact n.elim

theorem Selected.typed (h : Selected L P ctx c) (a : Section (ordinalSplit μ) X)
    (x : c.ty A = some X) (n : NonVar t) (r : c.term X t = some a) :
    (interpret L H P).Valid (.hasType ctx t A) :=
  ⟨G, h.ready, X, (h.type (H := H) A).trans x, a, h.denotes a n r⟩

theorem Selected.conversion (h : Selected L P ctx c) (a b : Section (ordinalSplit μ) X)
    (x : c.ty A = some X) (n : NonVar t) (n' : NonVar u)
    (r : c.term X t = some a) (r' : c.term X u = some b) (eq : a = b) :
    (interpret L H P).Valid (.convTerm ctx t u A) := by
  subst b
  exact ⟨G, h.ready, X, (h.type (H := H) A).trans x, a, h.denotes a n r, h.denotes a n' r'⟩

theorem Selected.formed (h : Selected L P ctx c) {l : Level} (hl : L.Allows l)
    (x : c.ty A = some X) (s : X.Small (H.size (index L l hl))) :
    (interpret L H P).Valid (.isType ctx A l) :=
  ⟨G, h.ready, X, (h.type (H := H) A).trans x, hl.1, index L l hl, rfl, s⟩

theorem Selected.reject (h : Selected L P ctx c) (x : c.ty A = some X)
    (n : NonVar t) (r : c.term X t = none) :
    ¬ (interpret L H P).Valid (.hasType ctx t A) := by
  rintro ⟨D, hd, Y, hy, a, ha⟩
  have eq := Option.some.inj (hd.1.symm.trans (h.ready (H := H)).1)
  subst D
  have eq' := Option.some.inj (hy.symm.trans ((h.type (H := H) A).trans x))
  subst Y
  have miss := (h.term (H := H) X t).trans r
  have hit : (interpret L H P).interpOtherTerm ctx G X t = some a := by
    cases t <;> first | exact ha | exact n.elim
  cases miss.symm.trans hit

end
end RzkBridge.Direct
