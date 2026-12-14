import RzkBridge.OrdinalIdentity
import RzkBridge.OrdinalPairs
import RzkBridge.SelectedBool

/-!
# The domain of pointed types

A point consists of a bottom-universe code and a section of its decoding.
Decoding the first projection gives the motive, and the second projection
gives a section of that motive. The Unit and Bool points distinguish the
two resulting fibers over the point context.
-/

open CategoryTheory Cardinal
open LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge.PointedDomain

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
    {B D : BisimplicialSet.{0}}

private abbrev P := ordinalComprehension μ

abbrev U (B : BisimplicialSet.{0}) := (K.family 0).U B

def genericCode (B : BisimplicialSet.{0}) : K.Code (U K B).display.total 0 :=
  (P.generic (U K B)).transport ((K.family 0).stable (U K B).display.proj)

private theorem transport_comp {Γ Θ : BisimplicialSet.{0}}
    {A A' : RealizedTable μ μ Γ} (e : A = A')
    (s : Section (ordinalSplit μ) A) (k : A.display.total ⟶ Θ) :
    (s.transport e).val ≫ changeSource (M := ordinalSplit μ) e k = s.val ≫ k := by
  cases e
  rfl

theorem read_genericCode (B : BisimplicialSet.{0}) :
    (K.family 0).sections _ (genericCode K B) = (K.family 0).map B := by
  let F := K.family 0
  let A := U K B
  let p := A.display.proj
  let e := F.stable p
  let q := A.property.regular.reindexMap p
  change ((P.generic A).transport e).val ≫ F.map A.display.total = F.map B
  rw [← F.map_reindex p, transport_comp]
  change (P.generic A).val ≫ q ≫ F.map B = _
  erw [← Category.assoc]
  have h : (P.generic A).val ≫ q = 𝟙 A.display.total := P.pair_generic A
  rw [h]
  exact Category.id_comp (F.map B)

theorem genericCode_pair (f : D ⟶ B) (a : Section (ordinalSplit μ) ((U K B).reindex f)) :
    K.subst (P.pair f (U K B) a).val (genericCode K B) =
      a.transport ((K.family 0).stable f) := by
  let F := K.family 0
  let A := U K B
  apply (F.sections D).injective
  rw [K.read_subst, read_genericCode]
  change (a.val ≫ (P.square f A).map) ≫ F.map B =
    (a.transport (F.stable f)).val ≫ F.map D
  rw [← F.map_reindex f, transport_comp, Category.assoc]
  rfl

abbrev E (B : BisimplicialSet.{0}) := K.decode 0 (genericCode K B)

theorem E_pair (f : D ⟶ B) (a : Section (ordinalSplit μ) ((U K B).reindex f)) :
    (E K B).reindex (P.pair f (U K B) a).val =
      K.decode 0 (a.transport ((K.family 0).stable f)) :=
  (K.decode_subst (P.pair f (U K B) a).val (genericCode K B)).symm.trans
    (congrArg (K.decode 0) (genericCode_pair K f a))

private theorem changeSource_comp {Γ Θ Ω : BisimplicialSet.{0}}
    {A A' : RealizedTable μ μ Γ} (e : A = A')
    (f : A.display.total ⟶ Θ) (g : Θ ⟶ Ω) :
    changeSource (M := ordinalSplit μ) e (f ≫ g) =
      changeSource (M := ordinalSplit μ) e f ≫ g := by
  cases e
  rfl

theorem E_reindex (f : D ⟶ B) :
    (E K B).reindex (changeSource (M := ordinalSplit μ) ((K.family 0).stable f)
      (P.square f (U K B)).map) = E K D := by
  rw [E, ← K.decode_subst]
  apply congrArg (K.decode 0)
  apply ((K.family 0).sections _).injective
  rw [K.read_subst, read_genericCode, read_genericCode, ← changeSource_comp]
  exact (K.family 0).map_reindex f

abbrev X (B : BisimplicialSet.{0}) :=
  (ordinalDependentSums hμ.isRegular).form (U K B) (E K B)

theorem X_reindex (f : D ⟶ B) : (X K hμ B).reindex f = X K hμ D := by
  refine ((ordinalDependentSums hμ.isRegular).form_reindex f (U K B) (E K B)).trans ?_
  generalize_proofs he at *
  have ee := E_reindex K f
  generalize (K.family 0).stable f = e at ee
  cases e
  exact congrArg ((ordinalDependentSums hμ.isRegular).form (U K D)) ee

theorem E_section (c : K.Code B 0) :
    (E K B).reindex c.val = K.decode 0 c := by
  let a := P.reindex (𝟙 B) c
  have hc : a.transport ((K.family 0).stable (𝟙 B)) = c := P.reindex_id c
  have h : (P.pair (𝟙 B) (U K B) a).val = c.val := by
    exact (P.pair_reindex (𝟙 B) c).trans (Category.id_comp _)
  exact (congrArg ((E K B).reindex) h).symm.trans
    ((E_pair K (𝟙 B) a).trans (congrArg (K.decode 0) hc))

def argument (c : K.Code B 0) (t : Section (ordinalSplit μ) (K.decode 0 c)) :
    Section (ordinalSplit μ) (X K hμ B) :=
  (ordinalDependentSums hμ.isRegular).pair ⟨c, t.transport (E_section K c).symm⟩

private abbrev sums := ordinalDependentSums hμ.isRegular
private abbrev Ω (B : BisimplicialSet.{0}) := (X K hμ B).display.total
private abbrev drop (B : BisimplicialSet.{0}) := (X K hμ B).display.proj
private abbrev codeMap (B : BisimplicialSet.{0}) := (P.square (drop K hμ B) (U K B)).map
private abbrev overCode (B : BisimplicialSet.{0}) := (E K B).reindex (codeMap K hμ B)

private def genericPair (B : BisimplicialSet.{0}) :
    Section (ordinalSplit μ)
      ((sums hμ).form ((U K B).reindex (drop K hμ B)) (overCode K hμ B)) :=
  (P.generic (X K hμ B)).transport
    ((sums hμ).form_reindex (drop K hμ B) (U K B) (E K B))

private def rawFirst (B : BisimplicialSet.{0}) :
    Section (ordinalSplit μ) ((U K B).reindex (drop K hμ B)) :=
  (sums hμ).fst (genericPair K hμ B)

def firstCode (B : BisimplicialSet.{0}) : K.Code (Ω K hμ B) 0 :=
  (rawFirst K hμ B).transport ((K.family 0).stable (drop K hμ B))

private def firstMap (B : BisimplicialSet.{0}) : Ω K hμ B ⟶ (U K B).display.total :=
  (P.pair (drop K hμ B) (U K B) (rawFirst K hμ B)).val

abbrev Y (B : BisimplicialSet.{0}) := K.decode 0 (firstCode K hμ B)

private theorem Y_eq (B : BisimplicialSet.{0}) :
    (E K B).reindex (firstMap K hμ B) = Y K hμ B :=
  E_pair K (drop K hμ B) (rawFirst K hμ B)

private abbrev rawSecondTy (B : BisimplicialSet.{0}) :=
  (overCode K hμ B).reindex (rawFirst K hμ B).val

private def rawSecond (B : BisimplicialSet.{0}) :
    Section (ordinalSplit μ) (rawSecondTy K hμ B) :=
  (sums hμ).snd (genericPair K hμ B)

private theorem rawSecond_eq (B : BisimplicialSet.{0}) :
    (E K B).reindex (firstMap K hμ B) = rawSecondTy K hμ B :=
  (E K B).reindex_comp (codeMap K hμ B) (rawFirst K hμ B).val

def body (B : BisimplicialSet.{0}) : Section (ordinalSplit μ) (Y K hμ B) :=
  (rawSecond K hμ B).transport ((rawSecond_eq K hμ B).symm.trans (Y_eq K hμ B))

private def pairMap (B : BisimplicialSet.{0}) : Ω K hμ B ⟶ (E K B).display.total :=
  (P.pair (rawFirst K hμ B).val (overCode K hμ B) (rawSecond K hμ B)).val ≫
    (P.square (codeMap K hμ B) (E K B)).map

private theorem pairMap_proj (B : BisimplicialSet.{0}) :
    pairMap K hμ B ≫ (E K B).display.proj = firstMap K hμ B := by
  unfold pairMap firstMap
  rw [Category.assoc]
  have h : (P.square (codeMap K hμ B) (E K B)).map ≫ (E K B).display.proj =
      (overCode K hμ B).display.proj ≫ codeMap K hμ B :=
    (P.square (codeMap K hμ B) (E K B)).commutes
  rw [h, ← Category.assoc]
  exact congrArg (fun k : Ω K hμ B ⟶ _ => k ≫ codeMap K hμ B)
    (P.pair (rawFirst K hμ B).val (overCode K hμ B) (rawSecond K hμ B)).property

private theorem pair_val {Γ : BisimplicialSet.{0}} {A : RealizedTable μ μ Γ}
    {F : RealizedTable μ μ A.display.total} (ab : PairSections (M := ordinalSplit μ) A F) :
    ((sums hμ).pair ab).val =
      (P.pair ab.1.val F ab.2).val ≫ A.sigmaComparison F hμ.isRegular := rfl

private theorem components_comparison (A : RealizedTable μ μ B)
    (F : RealizedTable μ μ A.display.total) (f : D ⟶ B)
    (z : Section (ordinalSplit μ) (((sums hμ).form A F).reindex f)) :
    let g := (P.square f A).map
    let e := (sums hμ).form_reindex f A F
    let ab := (sums hμ).components (z.transport e)
    ((P.pair ab.1.val (F.reindex g) ab.2).val ≫ (P.square g F).map) ≫
      A.sigmaComparison F hμ.isRegular = z.val ≫ (P.square f ((sums hμ).form A F)).map := by
  let x := (sums hμ).form A F
  let g := (P.square f A).map
  let e := (sums hμ).form_reindex f A F
  let a := z.transport e
  let ab := (sums hμ).components a
  let w : D ⟶ (F.reindex g).display.total := (P.pair ab.1.val (F.reindex g) ab.2).val
  let k : (x.reindex f).display.total ⟶ (A.sigma F hμ.isRegular).display.total :=
    (P.square f x).map
  let k' : ((A.reindex f).sigma (F.reindex g) hμ.isRegular).display.total ⟶
      (A.sigma F hμ.isRegular).display.total :=
    changeSource (M := ordinalSplit μ) e k
  let c := (A.reindex f).sigmaComparison (F.reindex g) hμ.isRegular
  change (w ≫ (P.square g F).map) ≫ A.sigmaComparison F hμ.isRegular = z.val ≫ k
  have hc : c ≫ k' = (P.square g F).map ≫ A.sigmaComparison F hμ.isRegular :=
    A.sigmaComparison_reindex F hμ.isRegular f
  have hw : w ≫ c = a.val :=
    (pair_val hμ ab).symm.trans (congrArg Subtype.val ((sums hμ).pair_components a))
  exact (Category.assoc w (P.square g F).map (A.sigmaComparison F hμ.isRegular)).trans
    ((congrArg (fun l : (F.reindex g).display.total ⟶ (A.sigma F hμ.isRegular).display.total =>
      w ≫ l) hc.symm).trans ((Category.assoc w c k').symm.trans
        ((congrArg (fun l => l ≫ k') hw).trans (transport_comp e z k))))

private theorem pairMap_comparison (B : BisimplicialSet.{0}) :
    pairMap K hμ B ≫ (U K B).sigmaComparison (E K B) hμ.isRegular = 𝟙 (Ω K hμ B) :=
  (components_comparison hμ (U K B) (E K B) (drop K hμ B) (P.generic (X K hμ B))).trans
    (P.pair_generic (X K hμ B))

private theorem argument_pairMap (c : K.Code B 0)
    (t : Section (ordinalSplit μ) (K.decode 0 c)) :
    (argument K hμ c t).val ≫ pairMap K hμ B =
      (P.pair c.val (E K B) (t.transport (E_section K c).symm)).val := by
  let k : (E K B).display.total ⟶ (X K hμ B).display.total :=
    (U K B).sigmaComparison (E K B) hμ.isRegular
  let w : B ⟶ (X K hμ B).display.total := (argument K hμ c t).val
  let z : B ⟶ (E K B).display.total :=
    (P.pair c.val (E K B) (t.transport (E_section K c).symm)).val
  let : IsIso k := (U K B).sigmaComparison_isIso (E K B) hμ.isRegular
  change w ≫ pairMap K hμ B = z
  apply (cancel_mono k).mp
  calc
    (w ≫ pairMap K hμ B) ≫ k = w ≫ (pairMap K hμ B ≫ k) := Category.assoc _ _ _
    _ = w ≫ 𝟙 _ := congrArg (fun l => w ≫ l) (pairMap_comparison K hμ B)
    _ = w := Category.comp_id w
    _ = z ≫ k := pair_val hμ ⟨c, t.transport (E_section K c).symm⟩

private theorem argument_firstMap (c : K.Code B 0)
    (t : Section (ordinalSplit μ) (K.decode 0 c)) :
    (argument K hμ c t).val ≫ firstMap K hμ B = c.val := by
  rw [← pairMap_proj, ← Category.assoc, argument_pairMap]
  exact (P.pair c.val (E K B) (t.transport (E_section K c).symm)).property

theorem motive_argument (c : K.Code B 0) (t : Section (ordinalSplit μ) (K.decode 0 c)) :
    (Y K hμ B).reindex (argument K hμ c t).val = K.decode 0 c := by
  rw [← Y_eq, ← RealizedTable.reindex_comp, argument_firstMap, E_section]

private theorem reindex_transport {A A' : RealizedTable μ μ B} (e : A = A')
    (f : D ⟶ B) (s : Section (ordinalSplit μ) A) :
    P.reindex f (s.transport e) =
      (P.reindex f s).transport (congrArg (fun T : RealizedTable μ μ B => T.reindex f) e) := by
  cases e
  rfl

private theorem pair_congr {T : RealizedTable μ μ B} {f g : D ⟶ B}
    (e : f = g) {S : RealizedTable μ μ D} (hf : T.reindex f = S) (hg : T.reindex g = S)
    (s : Section (ordinalSplit μ) S) :
    (P.pair f T (s.transport hf.symm)).val = (P.pair g T (s.transport hg.symm)).val := by
  cases e
  rfl

private theorem pair_body (B : BisimplicialSet.{0}) :
    (P.pair (firstMap K hμ B) (E K B)
      ((body K hμ B).transport (Y_eq K hμ B).symm)).val = pairMap K hμ B := by
  rw [body, Section.transport_trans]
  let f := (rawFirst K hμ B).val
  let G := E K B
  let g := codeMap K hμ B
  let e := rawSecond_eq K hμ B
  have h := P.pair_comp g f G ((rawSecond K hμ B).transport e.symm)
  have hh := Section.transport_trans e.symm e (rawSecond K hμ B)
  have hh' : ((rawSecond K hμ B).transport e.symm).transport e = rawSecond K hμ B := hh
  exact h.trans (congrArg (fun s : Section (ordinalSplit μ) (rawSecondTy K hμ B) =>
    (P.pair f (G.reindex g) s).val ≫ (P.square g G).map) hh')

private theorem pair_subst {Γ Δ Θ : BisimplicialSet.{0}} {T : RealizedTable μ μ Θ}
    (g : Γ ⟶ Θ) (f : Δ ⟶ Γ)
    (s : Section (ordinalSplit μ) (T.reindex g))
    {A : RealizedTable μ μ Δ} (e : T.reindex (f ≫ g) = A)
    (t : Section (ordinalSplit μ) A)
    (h : f ≫ (P.pair g T s).val = (P.pair (f ≫ g) T (t.transport e.symm)).val) :
    (P.reindex f s).transport ((T.reindex_comp g f).symm.trans e) = t := by
  have hp := (P.pair_precomp g f T s).symm.trans h
  have h' := congrArg (P.unpair (f ≫ g) T) (Subtype.ext hp)
  rw [P.unpair_pair, P.unpair_pair] at h'
  have hh := congrArg (Section.transport (M := ordinalSplit μ) e) h'
  rw [Section.transport_trans, Section.transport_trans] at hh
  exact hh

theorem body_argument (c : K.Code B 0) (t : Section (ordinalSplit μ) (K.decode 0 c)) :
    (P.reindex (argument K hμ c t).val (body K hμ B)).transport
      (motive_argument K hμ c t) = t := by
  let f := (argument K hμ c t).val
  let g := firstMap K hμ B
  let w := body K hμ B
  let s := w.transport (Y_eq K hμ B).symm
  have fg : f ≫ g = c.val := argument_firstMap K hμ c t
  let e := (congrArg (E K B).reindex fg).trans (E_section K c)
  have h : f ≫ (P.pair g (E K B) s).val =
      (P.pair (f ≫ g) (E K B) (t.transport e.symm)).val := calc
    _ = f ≫ pairMap K hμ B := congrArg (fun k => f ≫ k) (pair_body K hμ B)
    _ = (P.pair c.val (E K B) (t.transport (E_section K c).symm)).val :=
      argument_pairMap K hμ c t
    _ = _ := (pair_congr fg e (E_section K c) t).symm
  have hs := pair_subst g f s e t h
  unfold s at hs
  rw [reindex_transport, Section.transport_trans] at hs
  exact hs

def unitValue (B : BisimplicialSet.{0}) :
    Section (ordinalSplit μ) (K.decode 0 (K.unitName B)) :=
  ((ordinalUnitFamily K.unitBound).element B).transport (K.decode_unitName B).symm

def unitArgument : Section (ordinalSplit μ) (X K hμ pointContext) :=
  argument K hμ (K.unitName pointContext) (unitValue K pointContext)

def boolArgument : Section (ordinalSplit μ) (X K hμ pointContext) :=
  argument K hμ (SelectedBool.code K 0 pointContext) (SelectedBool.value K 0 pointContext false)

private theorem bool_values_ne :
    SelectedBool.value K 0 pointContext false ≠ SelectedBool.value K 0 pointContext true := by
  intro e
  have h := congrArg (fun a => a.val ≫ SelectedBool.read K 0 pointContext) e
  rw [SelectedBool.value_read, SelectedBool.value_read] at h
  let d : Degree := Opposite.op (SimplexCategory.mk 0)
  have test := congrArg (fun f => (f.app d).app d PUnit.unit) h
  exact Bool.noConfusion test

theorem decoded_ne :
    K.decode 0 (K.unitName pointContext) ≠ SelectedBool.decoded K 0 pointContext := by
  intro e
  have h := e.symm.trans (K.decode_unitName pointContext)
  apply bool_values_ne K
  have same := ((ordinalUnitFamily K.unitBound).unique
    ((SelectedBool.value K 0 pointContext false).transport h)).trans
    (((ordinalUnitFamily K.unitBound).unique
      ((SelectedBool.value K 0 pointContext true).transport h)).symm)
  have h' := congrArg (Section.transport (M := ordinalSplit μ) h.symm) same
  rw [Section.transport_trans, Section.transport_trans] at h'
  exact h'

theorem motive_ne :
    (Y K hμ pointContext).reindex (unitArgument K hμ).val ≠
      (Y K hμ pointContext).reindex (boolArgument K hμ).val := by
  intro e
  apply decoded_ne K
  exact (motive_argument K hμ (K.unitName pointContext) (unitValue K pointContext)).symm.trans
    (e.trans (motive_argument K hμ (SelectedBool.code K 0 pointContext)
      (SelectedBool.value K 0 pointContext false)))

end

end RzkBridge.PointedDomain
