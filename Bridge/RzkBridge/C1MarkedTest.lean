import RzkBridge.C1MovingGuard
import RzkBridge.C1ReedyLift
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Free componentwise marks for C1 relative tests

Phase III, split-guards §4 (specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`). The external index is terminal.
The value marks here range over all unions of vertical components containing
horizontal identities. A fixed C1 observer only supplies particular such marks.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.C1MarkedTest

universe u

/-- Moving tests use the given parameter edge. Fixed tests use the identity
of the given parameter vertex. -/
inductive Mode where
  | moving
  | fixed

def Mode.degree : Mode → ℕ
  | .moving => 1
  | .fixed => 0

abbrev Vertices (X : BisimplicialSet.{u}) (r : ℕ) := (X.obj (op ⦋r⦌)).obj (op ⦋0⦌)

abbrev edgeMap {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) := f.app (op ⦋1⦌)

abbrev degeneracy (X : BisimplicialSet.{u}) :
    X.obj (op ⦋0⦌) ⟶ X.obj (op ⦋1⦌) :=
  X.map (SimplexCategory.σ (0 : Fin 1)).op

/-- The parameter edge in its own bisimplicial set. -/
def Mode.edge (mode : Mode) {X : BisimplicialSet.{u}} :
    Vertices X mode.degree → Vertices X 1 :=
  match mode with
  | .moving => id
  | .fixed => degeneracy X |>.app (op ⦋0⦌)

theorem Mode.edge_natural (mode : Mode) {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (v : Vertices X mode.degree) :
    (edgeMap f).app (op ⦋0⦌) (mode.edge v) = mode.edge ((f.app (op ⦋mode.degree⦌)).app _ v) := by
  cases mode with
  | moving => rfl
  | fixed =>
    exact types_congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.σ (0 : Fin 1)).op)
      (op ⦋0⦌)) v

/-- The horizontal edge components that meet the horizontal identities. -/
def identityComponents (X : BisimplicialSet.{u}) : Set (SSet.π₀ (X.obj (op ⦋1⦌))) :=
  Set.range (SSet.mapπ₀ (degeneracy X))

/-- A union of vertical components of the horizontal edge column, containing
every horizontal identity. -/
structure Marks (X : BisimplicialSet.{u}) where
  components : Set (SSet.π₀ (X.obj (op ⦋1⦌)))
  identities_le : identityComponents X ⊆ components

def Marks.identities (X : BisimplicialSet.{u}) : Marks X := ⟨identityComponents X, le_rfl⟩

def Marks.full (X : BisimplicialSet.{u}) : Marks X := ⟨Set.univ, Set.subset_univ _⟩

/-- The marks under change of display or parameter are inverse images. -/
def Marks.pull {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (M : Marks Y) : Marks X where
  components := SSet.mapπ₀ (edgeMap f) ⁻¹' M.components
  identities_le := by
    rintro _ ⟨z, rfl⟩
    apply M.identities_le
    refine ⟨SSet.mapπ₀ (f.app (op ⦋0⦌)) z, ?_⟩
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
    exact congrArg (fun k => SSet.mapπ₀ k z)
      (f.naturality (SimplexCategory.σ (0 : Fin 1)).op).symm

section Tests

variable {X T N XN E : BisimplicialSet.{u}}
variable {p : X ⟶ T} {f : N ⟶ T} {x : XN ⟶ X} {n : XN ⟶ N}

/-- The vertical vertices of `N_r ×_(T_r) D_r`, flattened into pairs.
For the fixed mode the compatibility is along `T₀ ⟶ T₁`.
Components suffice because each vertical simplex is in the component of
any vertex and the marks are unions of whole components. -/
@[ext]
structure TestDomain (mode : Mode) (p : X ⟶ T) (f : N ⟶ T) (M : Marks X) where
  parameter : Vertices N mode.degree
  domain : Vertices X 1
  marked : SSet.π₀.mk domain ∈ M.components
  compatible : (edgeMap p).app _ domain = (edgeMap f).app _ (mode.edge parameter)

/-- The actual edge of the total, pairing the marked domain edge with
the moving parameter edge or the identity of its fixed parameter vertex. -/
noncomputable def TestDomain.edge {mode : Mode} {M : Marks X}
    (target : IsPullback x n p f) (v : TestDomain mode p f M) : Vertices XN 1 :=
  ((Types.exists_of_isPullback ((target.app (op ⦋1⦌)).app (op ⦋0⦌))
    v.domain (mode.edge v.parameter) v.compatible).choose)

theorem TestDomain.edge_fst {mode : Mode} {M : Marks X}
    (target : IsPullback x n p f) (v : TestDomain mode p f M) :
    (edgeMap x).app _ (v.edge target) = v.domain :=
  (Types.exists_of_isPullback ((target.app (op ⦋1⦌)).app (op ⦋0⦌))
    v.domain (mode.edge v.parameter) v.compatible).choose_spec.1

theorem TestDomain.edge_snd {mode : Mode} {M : Marks X}
    (target : IsPullback x n p f) (v : TestDomain mode p f M) :
    (edgeMap n).app _ (v.edge target) = mode.edge v.parameter :=
  (Types.exists_of_isPullback ((target.app (op ⦋1⦌)).app (op ⦋0⦌))
    v.domain (mode.edge v.parameter) v.compatible).choose_spec.2

/-- Every tested edge evaluates in a marked vertical component. -/
def Passes (mode : Mode) (MX : Marks X) (target : IsPullback x n p f)
    (MY : Marks E) (b : XN ⟶ E) : Prop :=
  ∀ v : TestDomain mode p f MX, SSet.mapπ₀ (edgeMap b) (SSet.π₀.mk (v.edge target)) ∈ MY.components

theorem passes_full (mode : Mode) (MX : Marks X) (target : IsPullback x n p f)
    (b : XN ⟶ E) : Passes mode MX target (Marks.full E) b :=
  fun _ => Set.mem_univ _

end Tests

section Criterion

open C1Guard

variable {K X T N L XN XL E : BisimplicialSet.{u}}
variable {p : X ⟶ T} {f : N ⟶ T} {x : XN ⟶ X} {n : XN ⟶ N}
variable {h : L ⟶ N} {l : XL ⟶ L} {i : XL ⟶ XN}
variable {mode : Mode} {MX : Marks X}
variable (target : IsPullback x n p f) (test : IsPullback l i h n)

/-- Transport an old test along the probe map over the same parameter. -/
def TestDomain.along (v : TestDomain mode p (h ≫ f) MX) :
    TestDomain mode p f MX where
  parameter := (h.app (op ⦋mode.degree⦌)).app _ v.parameter
  domain := v.domain
  marked := v.marked
  compatible := v.compatible.trans (congrArg ((edgeMap f).app (op ⦋0⦌))
    (mode.edge_natural h v.parameter))

theorem TestDomain.along_edge (v : TestDomain mode p (h ≫ f) MX) :
    (v.along).edge target =
      (edgeMap i).app _ (v.edge (test.flip.paste_horiz target)) := by
  apply Types.ext_of_isPullback ((target.app (op ⦋1⦌)).app (op ⦋0⦌))
  · rw [edge_fst]
    exact (v.edge_fst (test.flip.paste_horiz target)).symm
  · rw [edge_snd]
    let v' := v.edge (test.flip.paste_horiz target)
    change mode.edge ((h.app _).app _ v.parameter) = (edgeMap (i ≫ n)).app _ v'
    rw [← test.w]
    change mode.edge ((h.app _).app _ v.parameter) =
      (edgeMap h).app _ ((edgeMap l).app _ v')
    rw [show (edgeMap l).app _ v' = mode.edge v.parameter from v.edge_snd _, mode.edge_natural]

/-- Components of the new total that meet an old test. -/
def oldComponents : Set (SSet.π₀ (XN.obj (op ⦋1⦌))) :=
  Set.range (fun v : TestDomain mode p (h ≫ f) MX =>
    SSet.mapπ₀ (edgeMap i) (SSet.π₀.mk (v.edge (test.flip.paste_horiz target))))

/-- Each newly tested component of the total meets an identity or an old
test. Old tests are carried into the new total along its actual inclusion. -/
def Covered (mode : Mode) (MX : Marks X) : Prop :=
  ∀ v : TestDomain mode p f MX,
    SSet.π₀.mk (v.edge target) ∈ identityComponents XN ∪ oldComponents (mode := mode) (MX := MX)
      target test

/-- The least free marks that allow the old identity section to pass. -/
noncomputable def leastMarks (mode : Mode) (MX : Marks X) : Marks XN where
  components := identityComponents XN ∪ oldComponents (mode := mode) (MX := MX) target test
  identities_le := Set.subset_union_left

/-- The least marks criterion forces every extension of a passing old
value to pass, whether or not a face prescription is itself marked. -/
theorem passes_of_covered {MY : Marks E} {b : XN ⟶ E}
    (hc : Covered target test mode MX)
    (hb : Passes mode MX (test.flip.paste_horiz target) MY (i ≫ b)) :
    Passes mode MX target MY b := by
  intro v
  have hv : SSet.π₀.mk (v.edge target) ∈ (MY.pull b).components := by
    rcases hc v with hid | hold
    · exact (MY.pull b).identities_le hid
    · obtain ⟨old, eq⟩ := hold
      change SSet.mapπ₀ (edgeMap b) (SSet.π₀.mk (v.edge target)) ∈ MY.components
      rw [← eq, ← SSet.mapπ₀_comp_apply]
      exact hb old
  exact hv

/-- The identity display is the least-marks witness for necessity. -/
theorem passes_least_iff :
    Passes mode MX target (leastMarks target test mode MX) (𝟙 XN) ↔
      Covered target test mode MX := by
  simp only [Passes, Covered, leastMarks, NatTrans.id_app, SSet.mapπ₀_id_apply]

variable {j : K ⟶ XN} [Mono j] {q : E ⟶ XN}

/-- A lift of the actual relative square, together with the mark test
on its entire domain. -/
def HasPassingLift (mode : Mode) (MX : Marks X) (MY : Marks E)
    (a : TypedBoundary j q)
    (z : SmallReedyDisplay.Over a.proj (i ≫ 𝟙 XN)) : Prop :=
  Nonempty { b : (relativeTest a z).LiftStruct // Passes mode MX target MY b.l }

/-- Full value marks always retain exactly the unmarked relative lifts. -/
theorem hasPassingLift_full_iff (a : TypedBoundary j q)
    (z : SmallReedyDisplay.Over a.proj (i ≫ 𝟙 XN)) :
    HasPassingLift target mode MX (Marks.full E) a z ↔ (relativeTest a z).HasLift := by
  constructor
  · rintro ⟨⟨b, _⟩⟩
    exact CommSq.HasLift.mk' b
  · intro hb
    obtain ⟨b⟩ := hb.exists_lift
    exact ⟨⟨b, passes_full mode MX target b.l⟩⟩

private theorem lift_restrict (a : TypedBoundary j q)
    (z : SmallReedyDisplay.Over a.proj (i ≫ 𝟙 XN))
    (b : (relativeTest a z).LiftStruct) :
    i ≫ b.l = (a.underlying z).val := by
  simpa only [Category.assoc, relativeInclusion, prescribedMap, pushout.inl_desc_assoc,
    pushout.inl_desc] using congrArg (pushout.inl _ _ ≫ ·) b.fac_left

/-- The component condition upgrades an unmarked relative lift to a
passing one. The old section is the only input section subject to a test. -/
theorem hasPassingLift_of_covered (a : TypedBoundary j q)
    (z : SmallReedyDisplay.Over a.proj (i ≫ 𝟙 XN)) (MY : Marks E)
    (hc : Covered target test mode MX)
    (hz : Passes mode MX (test.flip.paste_horiz target) MY (a.underlying z).val)
    (hu : (relativeTest a z).HasLift) :
    HasPassingLift target mode MX MY a z := by
  obtain ⟨b⟩ := hu.exists_lift
  refine ⟨⟨b, passes_of_covered target test hc ?_⟩⟩
  rwa [lift_restrict a z b]

/-- The extension quantification is over Reedy displays on the new
test total and over every typed prescription on its face. -/
def EveryDisplayLifts (mode : Mode) (MX : Marks X) (j : K ⟶ XN) [Mono j] : Prop :=
  ∀ {E : BisimplicialSet.{u}} {q : E ⟶ XN}, IsReedyFibration q →
    ∀ (MY : Marks E) (a : TypedBoundary j q)
      (z : SmallReedyDisplay.Over a.proj (i ≫ 𝟙 XN)),
      Passes mode MX (test.flip.paste_horiz target) MY (a.underlying z).val →
        HasPassingLift target mode MX MY a z

/-- The component condition is necessary for every Reedy display to
have a passing lift. Test the identity display with the least marks. -/
theorem covered_of_everyDisplayLifts (he : EveryDisplayLifts target test mode MX j) :
    Covered target test mode MX := by
  let a : TypedBoundary j (𝟙 XN) := ⟨j, Category.comp_id _⟩
  let w : SmallReedyDisplay.Over (𝟙 XN) (i ≫ 𝟙 XN) := ⟨i, rfl⟩
  have hw : a.Agrees w := by
    intro D v e eq
    simpa only [Category.comp_id] using eq
  let z := (a.sections (i ≫ 𝟙 XN)).symm ⟨w, hw⟩
  have hz : (a.underlying z).val = i :=
    congrArg (fun v => v.val.val) ((a.sections (i ≫ 𝟙 XN)).apply_symm_apply ⟨w, hw⟩)
  have hp : Passes mode MX (test.flip.paste_horiz target) (leastMarks target test mode MX)
      (a.underlying z).val := by
    rw [hz]
    exact fun v => Or.inr ⟨v, rfl⟩
  obtain ⟨⟨b, hb⟩⟩ := he (isReedyFibration_of_isIso (𝟙 XN))
    (leastMarks target test mode MX) a z hp
  have eq : b.l = 𝟙 XN := by simpa only [Category.comp_id] using b.fac_right
  rw [eq] at hb
  exact (passes_least_iff target test).1 hb

/-- The column-anodyne condition on the relative union is independent
of the choice of typed values. Use the identity display to name the map. -/
def UnionAnodyne (j : K ⟶ XN) (i : XL ⟶ XN) : Prop :=
  ColumnAnodyne (relativeInclusion
    (show TypedBoundary j (𝟙 XN) from ⟨j, Category.comp_id _⟩) i (𝟙 XN))

/-- Pull back the two good maps of the original relative-union problem, then
apply that union test to the identity presentation of the chosen new total. -/
theorem unionAnodyne_of_good {K₀ : BisimplicialSet.{u}}
    {j₀ : K₀ ⟶ X} {k : K ⟶ K₀}
    (total : IsPullback x n p f) (probe : IsPullback l i h n)
    (face : IsPullback k j j₀ x) (hp : Good p) (hk : Good (j₀ ≫ p))
    (hh : ColumnAnodyne h) : UnionAnodyne j i := by
  have hn : Good n := hp.of_isPullback total
  have hjn : Good (j ≫ n) := hk.of_isPullback (face.paste_vert total)
  unfold UnionAnodyne
  exact C1MovingGuard.relativeInclusion_anodyne
    (show TypedBoundary j (𝟙 XN) from ⟨j, Category.comp_id _⟩)
    hn hjn (IsPullback.of_id_snd (f := n)).flip probe hh

/-- Under the unmarked relative union test, the mark condition is
exact for lifting all typed prescriptions and free value marks. -/
theorem everyDisplayLifts_iff (hu : UnionAnodyne j i) :
    EveryDisplayLifts target test mode MX j ↔ Covered target test mode MX := by
  refine ⟨covered_of_everyDisplayLifts target test, fun hc E q hq MY a z hz => ?_⟩
  exact hasPassingLift_of_covered target test a z MY hc hz
    ((C1ReedyLift.lifting (i := relativeInclusion a i (𝟙 XN)) hu hq).sq_hasLift
      (relativeTest a z))

end Criterion

section Reindex

variable {X X' T T' N XN E E' : BisimplicialSet.{u}}
variable {p : X ⟶ T} {p' : X' ⟶ T'} {s : X' ⟶ X} {σ : T' ⟶ T}
variable {f : N ⟶ T'} {x : XN ⟶ X'} {n : XN ⟶ N}
variable {mode : Mode} {MX : Marks X}
variable (parameter : IsPullback s p' p σ) (target : IsPullback x n p' f)

/-- Substitute the domain mark by inverse image. Keep the original
parameter edge or vertex of the probe in this substitution. -/
def TestDomain.project (v : TestDomain mode p' f (MX.pull s)) :
    TestDomain mode p (f ≫ σ) MX where
  parameter := v.parameter
  domain := (edgeMap s).app _ v.domain
  marked := v.marked
  compatible := by
    change (edgeMap (s ≫ p)).app _ v.domain = _
    rw [parameter.w]
    exact congrArg ((edgeMap σ).app (op ⦋0⦌)) v.compatible

theorem TestDomain.project_surjective :
    Function.Surjective (TestDomain.project (f := f) (mode := mode) (MX := MX) parameter) := by
  intro v
  obtain ⟨d, h₁, h₂⟩ := Types.exists_of_isPullback
    ((parameter.app (op ⦋1⦌)).app (op ⦋0⦌)) v.domain
    ((edgeMap f).app _ (mode.edge v.parameter)) v.compatible
  have hm : SSet.π₀.mk d ∈ (MX.pull s).components := by
    change SSet.π₀.mk ((edgeMap s).app _ d) ∈ MX.components
    rw [h₁]
    exact v.marked
  exact ⟨⟨v.parameter, d, hm, h₂⟩, TestDomain.ext rfl h₁⟩

/-- With the probe fixed, pulling back the marks identifies its tests
bijectively. The pullback square recovers the original domain entry. -/
theorem TestDomain.project_bijective :
    Function.Bijective (TestDomain.project (f := f) (mode := mode) (MX := MX) parameter) := by
  refine ⟨?_, TestDomain.project_surjective parameter⟩
  intro a b eq
  have w := congrArg (fun v : TestDomain mode p (f ≫ σ) MX => v.parameter) eq
  change a.parameter = b.parameter at w
  apply TestDomain.ext w
  apply Types.ext_of_isPullback ((parameter.app (op ⦋1⦌)).app (op ⦋0⦌))
  · exact congrArg TestDomain.domain eq
  · rw [a.compatible, b.compatible, w]

theorem TestDomain.project_edge (v : TestDomain mode p' f (MX.pull s)) :
    (v.project parameter).edge (target.paste_horiz parameter) = v.edge target := by
  apply Types.ext_of_isPullback (((target.paste_horiz parameter).app (op ⦋1⦌)).app (op ⦋0⦌))
  · rw [edge_fst]
    exact (congrArg ((edgeMap s).app (op ⦋0⦌)) (v.edge_fst target)).symm
  · rw [edge_snd, edge_snd]
    rfl

/-- Passing under simultaneous domain and value reindexing is equivalent
to passing after projection, on exactly the same probe. -/
theorem passes_reindex_iff (e : E' ⟶ E) (MY : Marks E) (b : XN ⟶ E') :
    Passes mode (MX.pull s) target (MY.pull e) b ↔
      Passes mode MX (target.paste_horiz parameter) MY (b ≫ e) := by
  constructor
  · intro hb v
    obtain ⟨v', rfl⟩ := TestDomain.project_surjective (mode := mode) (MX := MX) parameter v
    rw [TestDomain.project_edge parameter target]
    exact hb v'
  · intro hb v
    change SSet.mapπ₀ (edgeMap e) (SSet.mapπ₀ (edgeMap b) (SSet.π₀.mk (v.edge target))) ∈
      MY.components
    rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app]
    simpa only [TestDomain.project_edge parameter target] using hb (v.project parameter)

end Reindex

section ReindexLift

open C1Guard

variable {K K' X X' T T' N XN XL E E' : BisimplicialSet.{u}}
variable {p : X ⟶ T} {p' : X' ⟶ T'} {s : X' ⟶ X} {σ : T' ⟶ T}
variable {f : N ⟶ T'} {x : XN ⟶ X'} {n : XN ⟶ N}
variable {j : K ⟶ X} {j' : K' ⟶ X'} {q : E ⟶ X} {q' : E' ⟶ X'}
variable {k : K' ⟶ K} {e : E' ⟶ E} {i : XL ⟶ XN} [Mono j] [Mono j']
variable {mode : Mode} {MX : Marks X}
variable (parameter : IsPullback s p' p σ) (target : IsPullback x n p' f)
variable (a : TypedBoundary j q) (face : IsPullback k j' j s)
variable (display : IsPullback e q' q s)
variable (z : SmallReedyDisplay.Over (a.pull face display).proj (i ≫ x))

/-- Projection gives a passing lift of the original relative square.
The chosen reindexed lift is tracked by its actual value map. -/
theorem passingLift_project (MY : Marks E)
    (b : (relativeTest (a.pull face display) z).LiftStruct)
    (hb : Passes mode (MX.pull s) target (MY.pull e) b.l) :
    ∃ b₀ : (relativeTest a (C1MovingGuard.transportSection a face display z)).LiftStruct,
      b₀.l = b.l ≫ e ∧ Passes mode MX (target.paste_horiz parameter) MY b₀.l := by
  let cmp := relativeInclusion_pull a face display i x
  have w := cmp.hom.w
  change cmp.hom.left ≫ relativeInclusion a i (x ≫ s) =
    relativeInclusion (a.pull face display) i x ≫ 𝟙 XN at w
  rw [Category.comp_id] at w
  refine ⟨⟨b.l ≫ e, ?_, ?_⟩, rfl, (passes_reindex_iff parameter target e MY b.l).1 hb⟩
  · apply (cancel_epi cmp.hom.left).mp
    rw [← Category.assoc, w, ← Category.assoc, b.fac_left,
      C1MovingGuard.prescribedMap_pull a face display z]
  · rw [Category.assoc, display.w, ← Category.assoc, b.fac_right]

/-- An actual passing lift in the original relative square lifts
as a value map through the cartesian display square over the
chosen probe. Its prescribed face and its old section are retained. -/
theorem passingLift_pull (MY : Marks E)
    (b₀ : (relativeTest a (C1MovingGuard.transportSection a face display z)).LiftStruct)
    (hb₀ : Passes mode MX (target.paste_horiz parameter) MY b₀.l) :
    ∃ b : (relativeTest (a.pull face display) z).LiftStruct,
      b.l ≫ e = b₀.l ∧ Passes mode (MX.pull s) target (MY.pull e) b.l := by
  let cmp := relativeInclusion_pull a face display i x
  have w := cmp.hom.w
  change cmp.hom.left ≫ relativeInclusion a i (x ≫ s) =
    relativeInclusion (a.pull face display) i x ≫ 𝟙 XN at w
  rw [Category.comp_id] at w
  let b := display.lift b₀.l x b₀.fac_right
  have h₁ : b ≫ e = b₀.l := display.lift_fst _ _ _
  have h₂ : b ≫ q' = x := display.lift_snd _ _ _
  refine ⟨⟨b, ?_, h₂⟩, h₁, (passes_reindex_iff parameter target e MY b).2 ?_⟩
  · apply display.hom_ext
    · rw [Category.assoc, h₁, ← w, Category.assoc, b₀.fac_left,
        C1MovingGuard.prescribedMap_pull a face display z]
    · rw [Category.assoc, h₂]
      exact (relativeTest (a.pull face display) z).w.symm
  · rwa [h₁]

end ReindexLift

end RzkBridge.C1MarkedTest
