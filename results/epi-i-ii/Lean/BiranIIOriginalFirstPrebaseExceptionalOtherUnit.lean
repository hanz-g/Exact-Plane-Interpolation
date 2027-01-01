import BiranIIOriginalFirstPrebaseExceptionalSupport

/-! The original labelled exceptional ideals of every other cluster
are the unit ideal on each genuine marked affine Rees chart. All
are the unit ideal on the exact off-support identity chart. -/
namespace BiranII.OriginalFirstPrebaseExceptionalOtherUnit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalSupport
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "offLeg" V:arg h:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  (offtag V h))


private theorem comap_unit_of_no_supported_point
    {D X : Scheme.{u}} (I : X.IdealSheafData) (f : D ⟶ X)
    (H : ∀ x : ↥D, f x ∉ (I.support : Set ↥X)) :
    I.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff (I := I.comap f)).mp
  rw [Scheme.IdealSheafData.support_comap]
  apply le_antisymm ?_ bot_le
  intro x hx
  change f x ∈ (I.support : Set ↥X) at hx
  exact (H x hx).elim

theorem actual_original_first_prebase_other_exceptional_ideal_is_unit
    (i j : ι) (hne : j ≠ i) {x : Polynomial (A i)} (hx : x ∈ Jb i) :
    ((emb j).ker).comap (std i hx) = ⊤ := by
  let β : Spec (CommRingCat.of (Hi i hx)) ⟶ Zb := std i hx
  let f : Spec (CommRingCat.of (Hi i hx)) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A i)) (Hi i hx)))
  let rY : Xb ⟶ Y := pullback.fst π (originalParameterProjection k)
  let a : Spec (CommRingCat.of (Polynomial (A i))) ⟶ Spec (CommRingCat.of (A i)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.C : A i →+* Polynomial (A i)))
  have hβ : β ≫ proj = f ≫ jb i :=
    actual_original_first_glued_standard_rees_over_product (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  have ha : jb i ≫ rY = a ≫ v i := pullback.lift_fst _ _ _
  have hj : (mark j) ≫ rY = p j := pullback.lift_fst _ _ _
  apply comap_unit_of_no_supported_point
  intro z hz
  have hz' : proj (β z) ∈ Set.range (mark j) :=
    actual_original_first_prebase_exceptional_support_projects_to_label (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) j (β z) hz
  obtain ⟨y, hy⟩ := hz'
  have hz₁ : (jb i) (f z) = (mark j) y :=
    (Scheme.Hom.comp_apply f (jb i) z).symm.trans
      ((congrArg (fun (g : Spec (CommRingCat.of (Hi i hx)) ⟶ Xb) => g z) hβ.symm).trans
        ((Scheme.Hom.comp_apply β proj z).trans hy.symm))
  have hy' : rY ((mark j) y) = p j y :=
    (Scheme.Hom.comp_apply (mark j) rY y).symm.trans
      (congrArg (fun (g : Spec (CommRingCat.of k) ⟶ Y) => g y) hj)
  have hz₂ : rY ((jb i) (f z)) = v i (a (f z)) :=
    (Scheme.Hom.comp_apply (jb i) rY (f z)).symm.trans
      ((congrArg (fun (g : Spec (CommRingCat.of (Polynomial (A i))) ⟶ Y) => g (f z)) ha).trans
        (Scheme.Hom.comp_apply a (v i) (f z)))
  exact Set.disjoint_left.mp (avoid i j hne) ⟨a (f z), rfl⟩
    ⟨y, hy'.symm.trans ((congrArg rY hz₁.symm).trans hz₂)⟩

theorem actual_original_first_prebase_off_exceptional_ideal_is_unit
    (V : (Xb).Opens) (hV : V ≤ Wb) (j : ι) :
    ((emb j).ker).comap (offLeg V hV) = ⊤ := by
  let β : V.toScheme ⟶ Zb := offLeg V hV
  have H : IsPullback (𝟙 V.toScheme) β V.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (offtag V hV)
  have hβ : β ≫ proj = V.ι := H.w.symm.trans (Category.id_comp _)
  have hj : I ≤ (mark j).ker := by
    rw [hI]
    exact iInf_le _ j
  apply comap_unit_of_no_supported_point
  intro z hz
  have hz' : proj (β z) ∈ Set.range (mark j) :=
    actual_original_first_prebase_exceptional_support_projects_to_label (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) j (β z) hz
  have hSupp : proj (β z) ∈ (I.support : Set ↥(Xb)) :=
    (Scheme.IdealSheafData.support_antitone hj) ((mark j).range_subset_ker_support hz')
  have hy : V.ι z = proj (β z) :=
    (congrArg (fun (g : V.toScheme ⟶ Xb) => g z) hβ.symm).trans
      (Scheme.Hom.comp_apply β proj z)
  have hv' : V.ι z ∉ (I.support : Set ↥(Xb)) := hV z.property
  exact hv' (hy.symm ▸ hSupp)

end
end BiranII.OriginalFirstPrebaseExceptionalOtherUnit
