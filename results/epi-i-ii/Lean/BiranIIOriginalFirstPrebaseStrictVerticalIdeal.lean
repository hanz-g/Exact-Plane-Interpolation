import BiranIIOriginalFirstPrebaseStrictIntegral
import BiranIINativeIntegralRegularIdealPullback
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
/-! The genuine original S0 marked chart is open Cartesian over the
same original surface affine map v_i, with Bl_(ker ρ_i)(Spec A_i)
as the actual native Rees chart. This is not another base or mark. -/
namespace BiranII.OriginalFirstPrebaseStrictVerticalIdeal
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

/-! The exact old weighted vertical module, when pulled to the
true strict S0, is its actual image ideal module, over the same
structure. The closed restriction need not itself be flat. -/
theorem actual_original_first_prebase_strict_vertical_ideal_module
    [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (sV : Finset ι) (weightV : ι → ℕ) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ weightV i
    ∃ e : (Scheme.Modules.pullback j).obj JV.sheaf ≅ (JV.comap j).sheaf,
      e.hom ≫ (JV.comap j).sheafι = nativePulledIncludedIdeal j JV := by
  classical
  intro j JV
  let pY : Xb ⟶ Y := pullback.fst π (originalParameterProjection k)
  let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pY)
  obtain ⟨hInt,x,hx⟩ := actual_original_first_prebase_strict_integral_and_off_mark
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
  let _ : IsIntegral (Ipre).subscheme := hInt
  obtain ⟨l,hl⟩ := actual_original_first_prebase_strict_surface_image_factors_through_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have H := actual_original_first_prebase_absolute_zero_surface_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hY := actual_original_first_prebase_absolute_zero_to_surface_readback
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hU : l ≫ uY = u := by
    change l ≫ uY = j ≫ (proj ≫ pY)
    rw [hY]
    calc
      _ = (l ≫ m₀) ≫ (proj ≫ pY) := by
        change l ≫ (m₀ ≫ proj) ≫ pY = (l ≫ m₀) ≫ (proj ≫ pY)
        simp only [Category.assoc]
      _ = _ := congrArg (· ≫ (proj ≫ pY)) hl
  have hJY : j ≫ proj = u ≫ sY := by
    calc
      _ = (l ≫ m₀) ≫ proj := congrArg (· ≫ proj) hl.symm
      _ = l ≫ (m₀ ≫ proj) := Category.assoc _ _ _
      _ = l ≫ (uY ≫ sY) := congrArg (l ≫ ·) H.w.symm
      _ = (l ≫ uY) ≫ sY := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ sY) hU
  have hx' : u x ∈ (sY ⁻¹ᵁ Wb : Y.Opens) := by
    change u x ∈ (↑(sY ⁻¹ᵁ Wb) : Set ↥Y)
    rw [actual_original_first_prebase_zero_preimage_off_support π p hbase I hI]
    exact hx
  have hProjx : proj (j x) = sY (u x) := by
    have he := congrArg (fun (g : (Ipre).subscheme ⟶ Xb) => g x) hJY
    exact (Scheme.Hom.comp_apply j proj x).symm.trans
      (he.trans (Scheme.Hom.comp_apply u sY x))
  have hxI : proj (j x) ∉ I.support := by
    rw [hProjx]
    exact hx'
  let K (i : ι) : (Zb).IdealSheafData :=
    ((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj
  have hK (i : ι) : (K i).support ≤ (I.comap proj).support := by
    apply Scheme.IdealSheafData.support_antitone
    apply Scheme.IdealSheafData.comap_mono
    rw [hI]
    exact iInf_le _ i
  have hBound (s : Finset ι) : (∏ i ∈ s, (K i) ^ weightV i).support ≤ (I.comap proj).support := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Scheme.IdealSheafData.one_eq_top,Scheme.IdealSheafData.support_top,bot_le]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Scheme.IdealSheafData.support_mul]
      apply sup_le _ ih
      cases weightV i with
      | zero =>
        simp only [pow_zero,Scheme.IdealSheafData.one_eq_top,Scheme.IdealSheafData.support_top,bot_le]
      | succ w =>
        rw [Scheme.IdealSheafData.support_pow_succ]
        exact hK i
  have hJV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV weightV
  have hOff : ∃ z : (Ipre).subscheme, j z ∉ JV.support := by
    refine ⟨x,?_⟩
    intro hxV
    have hc : j x ∈ (I.comap proj).support := (hBound sV) hxV
    rw [Scheme.IdealSheafData.support_comap] at hc
    exact hxI hc
  exact actual_native_integral_regular_ideal_pullback j JV hJV hOff

end
end BiranII.OriginalFirstPrebaseStrictVerticalIdeal
