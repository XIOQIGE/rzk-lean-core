import RzkBridge.DirectFaces

/-!
# Checked variable maps on actual dependent telescopes

Construct the semantic map from the raw lookup equations. At each
source extension, the weakened target declaration supplies the
section in the pullback of the evaluated source type.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Formation
open Substitution

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {Γ Δ : TyCtx} {ρ : TermRenaming} {F : Tel μ}

def Matches (Γ Δ : TyCtx) (ρ : TermRenaming) : Prop :=
  ∀ i A, Γ[i]? = some (.id, A) → ∃ B,
    Δ[ρ i]? = some (.id, B) ∧ (annotation A i).renameTerm ρ = annotation B (ρ i)

theorem Matches.codes (h : Matches Γ Δ ρ) : Terms.MapsCodes Γ Δ ρ := by
  intro i l e
  obtain ⟨B, q, p⟩ := h i _ e
  cases B <;> simp [annotation, Expr.renameTerm] at p
  subst_vars
  exact q

theorem Matches.tail {A : Expr} (h : Matches ((.id, A) :: Γ) Δ ρ) :
    Matches Γ Δ (fun i => ρ (i+1)) := by
  intro i B e
  obtain ⟨C, q, f⟩ := h (i+1) B e
  refine ⟨C, q, ?_⟩
  simp only [annotation, Expr.renameTerm_comp] at f ⊢
  exact f

private theorem isSubst (A : Expr) (Ξ : CubeCtx) (ρ : TermRenaming) :
    A.renameTerm ρ = A.substTerm Ξ (fun i => .var (ρ i)) := by
  rw [← Expr.substTerm_id (A.renameTerm ρ) Ξ, Expr.substTerm_renameTerm]

theorem Telescope.rename {B : BisimplicialSet.{u}} (d : Telescope H Γ)
    (s : Slots L H Δ F) (decl : Declarations H large Δ F) (f : F.1 ⟶ B)
    (matchTy : Matches Γ Δ ρ) :
    ∃ (G : Tel μ) (τ : F.1 ⟶ G.1) (p : G.1 ⟶ B),
      telescope H large B Γ = some G ∧ Projects B G p ∧ τ ≫ p = f ∧
      Renames G F ρ τ ∧ Slots L H Γ G := by
  induction d generalizing ρ with
  | nil =>
    refine ⟨⟨B, .base (M := ordinalSplit μ) B⟩, f, 𝟙 B, rfl, .base, Category.comp_id _, ?_, ?_⟩
    · intro i v h; cases h
    · intro i l h; cases h
  | @extend Γ A l _ a ih =>
    obtain ⟨G, τ, p, g, proj, over, r, src⟩ := ih matchTy.tail
    have m := Moves.renaming r src s matchTy.tail.codes
    obtain ⟨_, X, e, _⟩ := a.compute (hμ := large) src
    obtain ⟨C, q, eq⟩ := matchTy 0 A rfl
    obtain ⟨_, ⟨Y, v⟩, _, ev, lookup⟩ := decl q
    have eq' : A.substTerm [] (fun i => .var (ρ (i+1))) = annotation C (ρ 0) := by
      rw [← isSubst]
      rw [annotation, Expr.renameTerm_comp] at eq
      exact eq
    have ty := a.natural (Ξ := []) m e
    rw [eq'] at ty
    have same : Y = X.reindex τ := Option.some.inj (ev.symm.trans ty)
    subst Y
    let u := (ordinalComprehension μ).pair τ X v
    have sq : u.val ≫ X.display.proj = τ := u.property
    refine ⟨push G X, u.val, X.display.proj ≫ p, ?_, .extend _ proj, ?_, ?_, extend_slots src e⟩
    · rw [telescope, g, Option.bind_some, e, Option.map_some]
    · rw [← Category.assoc, sq, over]
    · intro i b z
      cases i with
      | zero =>
        have h : top X = b := Option.some.inj z
        rw [← h]
        exact lookup.trans (congrArg some (top_pair τ X v).symm)
      | succ i =>
        erw [slot_succ, Option.map_eq_some_iff] at z
        obtain ⟨w, h, rfl⟩ := z
        rw [← pull_comp, sq]
        exact r h

end
end RzkBridge.Direct.Formation

namespace RzkBridge.Direct.Shapes
open Formation Substitution LocalBranches
noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {γ : Context} {Δ : TyCtx} {ρ : TermRenaming}

theorem checked (h : CheckedTermRenaming L γ Δ ρ) :
    CheckedTermSubst L γ Δ (fun i => .var (ρ i)) where
  target := h.target
  scopeProof _ hi := decide_eq_true (h.scopeProof hi)
  imageTyping i A e := by
    obtain ⟨C, lookup, eq⟩ := h.lookup i A e
    rw [← Formation.isSubst, eq]
    exact .var h.target lookup

theorem assignRenaming (large : μ.IsInaccessible) (src : Telescope H γ.types)
    (dst : Telescope H Δ) (h : CheckedTermRenaming L γ Δ ρ) :
    let t : TermSubst := fun i => .var (ρ i)
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1)
      (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
      (f : telescope H large (base γ.cubes γ.topes) Δ = some F),
      τ ≫ dropTo G (root e).1 = dropTo F (root f).1 ∧
      assign F ((points (γ.retype Δ)).pull (dropTo F (root f).1)) G.2
        (over F G ((root f).1.trans (root e).1.symm)) t = some τ ∧
      Renames G F ρ τ ∧ Moves H γ.types Δ G F t τ := by
  obtain ⟨F, f, _, s, decl⟩ := dst.compute (hμ := large) (base γ.cubes γ.topes)
  have m : Matches γ.types Δ ρ := h.lookup
  obtain ⟨G, τ, p, e, proj, v, r, g⟩ := src.rename s decl (dropTo F (root f).1) m
  obtain ⟨a, rfl⟩ := projects proj
  refine ⟨G, F, τ, e, f, v, ?_, r, Moves.renaming r g s m.codes⟩
  apply (assign_iff (G := G)).mpr
  refine ⟨?_, Images.rename r⟩
  have w := congrArg (fun z => z ≫ eqToHom a.symm) v
  simpa [over, dropTo] using w

theorem renamedEquality {G : Tel μ} {p : Horizontal.Points γ G.1} {T : RealizedTable μ μ G.1}
    {A x y : Expr} {l : Level} (hints : Terms.Hints)
    (d : Telescope H γ.types)
    (ctx : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (a : Form H γ.types A l) (ty : evaluate H large γ.types G A = some T)
    (pts : (atlas μ).points γ G = some p)
    (left : Rule G T p L A (𝟙 G.1) γ x) (right : Rule G T p L A (𝟙 G.1) γ y)
    (eq : Equality G T p L A (𝟙 G.1) γ x y)
    (dst : Telescope H Δ) (h : CheckedTermRenaming L γ Δ ρ) :
    let I := combined (L := L) H large hints
    let j := Judgment.termEq γ x y A
    let t : TermSubst := fun i => .var (ρ i)
    Derivable L j ∧ I.Valid j ∧ Derivable L (j.substTerm Δ t) ∧ I.Valid (j.substTerm Δ t) ∧
    ∃ (F : Tel μ) (τ : F.1 ⟶ G.1) (v : Section (ordinalSplit μ) T),
      I.ContextReady (γ.retype Δ) F ∧
      I.interpType (γ.retype Δ) F (A.substTerm γ.cubes t) = some (T.reindex τ) ∧
      I.TermDenotes γ G T x v ∧ I.TermDenotes γ G T y v ∧
      I.TermDenotes (γ.retype Δ) F (T.reindex τ) (x.substTerm γ.cubes t)
        ((ordinalComprehension μ).reindex τ v) ∧
      I.TermDenotes (γ.retype Δ) F (T.reindex τ) (y.substTerm γ.cubes t)
        ((ordinalComprehension μ).reindex τ v) := by
  obtain ⟨W, F, τ, e, f, _, hit, _, m⟩ := assignRenaming large d dst h
  have same := Option.some.inj (e.symm.trans ctx)
  subst W
  have src := Option.some.inj (pts.symm.trans (selected (G := G) (γ := γ) (root ctx).1))
  subst p
  have next := selected (G := F) (γ := γ.retype Δ) (root f).1
  have track := tracks (Δ := Δ) (γ := γ) (G := G) (F := F) (root ctx).1 (root f).1 hit
  obtain ⟨r, _, s, _, v, b, c, i, j⟩ := eq.formation left right d dst ctx f a ty (checked h)
    m.codes pts next hit track
  have z := a.natural (Ξ := γ.cubes) m ty
  have source := Restricted.keep (faces := faces H large) (base := base) (hints := hints)
    (ctx := γ) ty
  have target := Restricted.keep (faces := faces H large) (base := base) (hints := hints)
    (ctx := γ.retype Δ) z
  have k := denotes (I := restricted (L := L) H large hints) rfl pts (compatibleRestricted pts b) b
  have l := denotes (I := restricted (L := L) H large hints) rfl pts (compatibleRestricted pts c) c
  have u := denotes (I := restricted (L := L) H large hints) rfl next (compatibleRestricted next i) i
  have w := denotes (I := restricted (L := L) H large hints) rfl next (compatibleRestricted next j) j
  have sc := (slotsOfTelescope (base := base) (γ := γ) d ctx r.checkedContext).1
  have tc := (slotsOfTelescope (base := base) (γ := γ.retype Δ) dst f h.target).1
  exact ⟨r, ⟨G, sc, T, source, v, k, l⟩,
    s, ⟨F, tc, _, target, _, u, w⟩,
    F, τ, v, tc, target, k, l, u, w⟩

theorem renamedSound {hints : Terms.Hints} {φ : Tope} {A x : Expr} {l : Level}
    (r : Restricted.Rule H large hints (faces H large) base γ A φ x l)
    (dst : Telescope H Δ) (h : CheckedTermRenaming L γ Δ ρ)
    (labels : Labels hints hints (γ.withFace φ) Δ (fun i => .var (ρ i)) x) :
    let R := Expr.restrict A φ x
    let j := Judgment.isType γ R l
    let k := Judgment.subType γ R A (.lam R (.var 0))
    let I := combined (L := L) H large hints
    let t : TermSubst := fun i => .var (ρ i)
    (Derivable L j ∧ I.Valid j ∧ Derivable L (j.substTerm Δ t) ∧ I.Valid (j.substTerm Δ t)) ∧
    (Derivable L k ∧ I.Valid k ∧ Derivable L (k.substTerm Δ t) ∧ I.Valid (k.substTerm Δ t)) := by
  obtain ⟨_, _, _, e, f, v, _, rename, m⟩ := assignRenaming large r.tel dst h
  exact actionSound r dst e f v m (Terms.Images.renaming rename) labels (checked h)

end
end RzkBridge.Direct.Shapes
