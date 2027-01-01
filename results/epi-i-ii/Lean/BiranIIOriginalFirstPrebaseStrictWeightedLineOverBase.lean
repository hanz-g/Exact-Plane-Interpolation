import BiranIIOriginalFirstPrebaseStrictVerticalIdeal
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import EPIActualSiteTensorPureSection

/-! The literal original prebase weighted line factors over the original base marked ideal, not an unrelated blowup model. -/
namespace BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesMarkedPiece
open BiranII.FirstStrictNativeReesProjInclusion HomogeneousLocalization

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseStrictMarkedPiece BiranII.FirstStrictNativeReesProjection
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

open BiranII.OriginalFirstPrebaseStrictNativeChart BiranII.OriginalFirstPrebaseStrictNativeOffChart
open BiranII.OriginalFirstStrictMarkedCentreCover BiranII.OriginalMarkedCoordinateRegularPair
open BiranII.SelectedNativeVerticalIntegralCover TopologicalSpace
open scoped nonZeroDivisors

open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstPrebaseStrictIntegral BiranII.NativeIntegralRegularIdealPullback
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback
open scoped BigOperators


open BiranII.OriginalFirstPrebaseStrictVerticalIdeal
open EPI.ActualSiteTensorSection
open AlgebraicGeometry.Scheme.IdealSheafData

theorem actual_original_first_prebase_strict_weight_ideal_comap
    (sV : Finset ι) (weightV : ι → ℕ) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ weightV i
    let K : Y.IdealSheafData := ∏ i ∈ sV, (p i).ker ^ weightV i
    JV.comap j = K.comap u := by
  intro j u JV K
  obtain ⟨l,hl⟩ := actual_original_first_prebase_strict_surface_image_factors_through_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have HC := actual_original_first_prebase_absolute_zero_surface_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hRead := actual_original_first_prebase_absolute_zero_to_surface_readback
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hU : l ≫ uY = u := by
    change l ≫ uY = j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    rw [hRead]
    calc
      _ = (l ≫ m₀) ≫ (proj ≫ pullback.fst π (originalParameterProjection k)) := by
        simp only [Category.assoc]
      _ = _ := congrArg (· ≫ (proj ≫ pullback.fst π (originalParameterProjection k))) hl
  have hJY : j ≫ proj = u ≫ sY := by
    calc
      _ = (l ≫ m₀) ≫ proj := congrArg (· ≫ proj) hl.symm
      _ = l ≫ (m₀ ≫ proj) := Category.assoc _ _ _
      _ = l ≫ (uY ≫ sY) := congrArg (l ≫ ·) HC.w.symm
      _ = (l ≫ uY) ≫ sY := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ sY) hU
  let _ : IsClosedImmersion (parameterZero (k := k)) := by
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))))
    exact IsClosedImmersion.spec_of_surjective _ (fun z => ⟨Polynomial.C z,by simp⟩)
  let _ : IsClosedImmersion sY :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (actual_original_first_prebase_surface_zero_section_cartesian π).flip inferInstance
  have hMark (i : ι) :
      (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker.comap sY = (p i).ker := by
    rw [← actual_original_zero_roster_mark_is_surface_section π p hbase i]
    let _ : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
    let _ : IsClosedImmersion (p i ≫ sY) := inferInstance
    have H : IsPullback (p i) (𝟙 _) sY (p i ≫ sY) :=
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := p i)
        (f := p i ≫ sY) (g := sY) ⟨by simp⟩).flip
    have hKerPB : (pullback.fst sY (p i ≫ sY)).ker = (p i).ker :=
      (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom (pullback.fst sY (p i ≫ sY))).symm.trans
        (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Y => f.ker) H.isoPullback_hom_fst)
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (p i ≫ sY) sY,hKerPB]
  change (∏ i ∈ sV,
    (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj)^weightV i).comap j =
      (∏ i ∈ sV, (p i).ker^weightV i).comap u
  rw [comap_prod,comap_prod]
  simp only [comap_pow]
  apply Finset.prod_congr rfl
  intro i _hi
  rw [← comap_comp,hJY,comap_comp,hMark i]

theorem actual_original_first_prebase_strict_weighted_line_over_base
    [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (sV : Finset ι) (weightV : ι → ℕ) (D₀ : Y.Modules) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ weightV i
    let K : Y.IdealSheafData := ∏ i ∈ sV, (p i).ker ^ weightV i
    let D := (Scheme.Modules.pullback u).obj D₀
    let Mpre := siteTensor D ((Scheme.Modules.pullback j).obj JV.sheaf)
    Nonempty (Mpre ≅ siteTensor D (K.comap u).sheaf) := by
  intro j u JV K D Mpre
  have hEq := actual_original_first_prebase_strict_weight_ideal_comap
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) sV weightV
  obtain ⟨e,_he⟩ := actual_original_first_prebase_strict_vertical_ideal_module
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale sV weightV
  let eJ : (JV.comap j).sheaf ≅ (K.comap u).sheaf :=
    eqToIso (congrArg (fun H : (Ipre).subscheme.IdealSheafData => H.sheaf) hEq)
  exact ⟨TauCeti.SheafOfModules.tensorProductCongrRight (Ipre).subscheme.sheaf (M := D) (e ≪≫ eJ)⟩

end
end BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
