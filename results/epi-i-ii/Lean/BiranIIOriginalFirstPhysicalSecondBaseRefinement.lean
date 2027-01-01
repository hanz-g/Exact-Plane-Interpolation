import BiranIIOriginalFirstPhysicalSigmaGoodOpenMarks

/-! Compare two actual open restrictions of the same original relative
first family, keeping every original marked section under the comparison. -/
namespace BiranII.OriginalFirstPhysicalSecondBaseRefinement
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)



open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondRefinementBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "S" => (physicalSecondRefinementBase R)
local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "inc" h:arg => (Scheme.homOfLE (physicalSecondRefinementBase R) h)

private theorem physicalSecondBaseRefinementComm (t : R)
    {D D' : (physicalSecondRefinementBase R).Opens} (h : D' ≤ D) :
    pullback.fst (f t) D'.ι ≫ f t =
      (pullback.snd (f t) D'.ι ≫ inc h) ≫ D.ι := by
  have hc : pullback.fst (f t) D'.ι ≫ f t =
      pullback.snd (f t) D'.ι ≫ D'.ι := pullback.condition
  exact hc.trans
    ((congrArg (pullback.snd (f t) D'.ι ≫ ·) ((S).homOfLE_ι h).symm).trans
      (Category.assoc (pullback.snd (f t) D'.ι) (inc h) D.ι).symm)

def originalFirstPhysicalSecondBaseRefinement (t : R)
    {D D' : (physicalSecondRefinementBase R).Opens} (h : D' ≤ D) :
    B t D' ⟶ B t D :=
  (IsPullback.of_hasPullback (f t) D.ι).lift (pullback.fst (f t) D'.ι)
    (pullback.snd (f t) D'.ι ≫ inc h)
    (physicalSecondBaseRefinementComm (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t h)

local notation "cmp" => (originalFirstPhysicalSecondBaseRefinement (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_physical_second_base_refinement_projections (t : R)
    {D D' : (physicalSecondRefinementBase R).Opens} (h : D' ≤ D) :
    cmp t h ≫ pullback.fst (f t) D.ι = pullback.fst (f t) D'.ι ∧
    cmp t h ≫ pullback.snd (f t) D.ι = pullback.snd (f t) D'.ι ≫ inc h :=
  ⟨(IsPullback.of_hasPullback (f t) D.ι).lift_fst _ _ _,
   (IsPullback.of_hasPullback (f t) D.ι).lift_snd _ _ _⟩

theorem actual_original_first_physical_second_base_refinement_cartesian (t : R)
    {D D' : (physicalSecondRefinementBase R).Opens} (h : D' ≤ D) :
    IsPullback (cmp t h) (pullback.snd (f t) D'.ι) (pullback.snd (f t) D.ι) (inc h) := by
  have hrect : IsPullback (pullback.fst (f t) D'.ι) (pullback.snd (f t) D'.ι)
      (f t) (inc h ≫ D.ι) := by
    rw [(S).homOfLE_ι h]
    exact IsPullback.of_hasPullback (f t) D'.ι
  exact IsPullback.of_right' hrect (IsPullback.of_hasPullback (f t) D.ι)

theorem actual_original_first_physical_second_base_refinement_mark
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    {D D' : (physicalSecondRefinementBase R).Opens} (h : D' ≤ D) (a : Σ i, Marks i) :
    q t r M D' a ≫ cmp t h = inc h ≫ q t r M D a := by
  let T : Scheme.{u} := pullback Pu (mu t)
  let δ : D'.toScheme ⟶ D.toScheme := inc h
  let β : B t D' ⟶ B t D := cmp t h
  let x : D'.toScheme ⟶ B t D' := q t r M D' a
  let y : D.toScheme ⟶ B t D := q t r M D a
  let g : S ⟶ T := m t r M a
  let pr : B t D ⟶ T := pullback.fst (f t) D.ι
  let p' : B t D' ⟶ T := pullback.fst (f t) D'.ι
  let u : B t D ⟶ D.toScheme := pullback.snd (f t) D.ι
  let u' : B t D' ⟶ D'.toScheme := pullback.snd (f t) D'.ι
  have hi : δ ≫ D.ι = D'.ι := (S).homOfLE_ι h
  have hb : β ≫ pr = p' ∧ β ≫ u = u' ≫ δ :=
    actual_original_first_physical_second_base_refinement_projections (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t h
  have hx : x ≫ p' = D'.ι ≫ g ∧ x ≫ u' = 𝟙 D'.toScheme :=
    actual_original_first_physical_sigma_open_mark_projections (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D' a
  have hy : y ≫ pr = D.ι ≫ g ∧ y ≫ u = 𝟙 D.toScheme :=
    actual_original_first_physical_sigma_open_mark_projections (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a
  change x ≫ β = δ ≫ y
  apply pullback.hom_ext
  · change (x ≫ β) ≫ pr = (δ ≫ y) ≫ pr
    calc
      _ = x ≫ p' := (Category.assoc _ _ _).trans (congrArg (x ≫ ·) hb.1)
      _ = D'.ι ≫ g := hx.1
      _ = (δ ≫ D.ι) ≫ g := congrArg (· ≫ g) hi.symm
      _ = δ ≫ (D.ι ≫ g) := Category.assoc _ _ _
      _ = δ ≫ y ≫ pr := congrArg (δ ≫ ·) hy.1.symm
      _ = _ := (Category.assoc _ _ _).symm
  · change (x ≫ β) ≫ u = (δ ≫ y) ≫ u
    calc
      _ = x ≫ u' ≫ δ := (Category.assoc _ _ _).trans (congrArg (x ≫ ·) hb.2)
      _ = (x ≫ u') ≫ δ := (Category.assoc _ _ _).symm
      _ = 𝟙 D'.toScheme ≫ δ := congrArg (· ≫ δ) hx.2
      _ = δ := Category.id_comp _
      _ = δ ≫ 𝟙 D.toScheme := (Category.comp_id _).symm
      _ = δ ≫ y ≫ u := congrArg (δ ≫ ·) hy.2.symm
      _ = _ := (Category.assoc _ _ _).symm

theorem actual_original_first_physical_second_base_refinement_comp (t : R)
    {D D' D'' : (physicalSecondRefinementBase R).Opens} (h : D'' ≤ D') (gk : D' ≤ D) :
    cmp t h ≫ cmp t gk = cmp t (h.trans gk) := by
  have hp := actual_original_first_physical_second_base_refinement_projections
    (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t h
  have hq := actual_original_first_physical_second_base_refinement_projections
    (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t gk
  have htotal := actual_original_first_physical_second_base_refinement_projections
    (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t (h.trans gk)
  apply pullback.hom_ext
  · calc
      _ = cmp t h ≫ pullback.fst (f t) D'.ι :=
        (Category.assoc _ _ _).trans (congrArg (cmp t h ≫ ·) hq.1)
      _ = pullback.fst (f t) D''.ι := hp.1
      _ = _ := htotal.1.symm
  · calc
      _ = cmp t h ≫ pullback.snd (f t) D'.ι ≫ inc gk :=
        (Category.assoc _ _ _).trans (congrArg (cmp t h ≫ ·) hq.2)
      _ = (cmp t h ≫ pullback.snd (f t) D'.ι) ≫ inc gk := (Category.assoc _ _ _).symm
      _ = (pullback.snd (f t) D''.ι ≫ inc h) ≫ inc gk := congrArg (· ≫ inc gk) hp.2
      _ = pullback.snd (f t) D''.ι ≫ (inc h ≫ inc gk) := Category.assoc _ _ _
      _ = pullback.snd (f t) D''.ι ≫ inc (h.trans gk) :=
        congrArg (pullback.snd (f t) D''.ι ≫ ·) ((S).homOfLE_homOfLE h gk)
      _ = _ := htotal.2.symm

end
end BiranII.OriginalFirstPhysicalSecondBaseRefinement
