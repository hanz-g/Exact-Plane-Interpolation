import BiranIIOriginalFirstPrebaseStrictWeightedLineOverBase
import BiranIINativeOldWeightedReesPushforwardExact
import BiranIINativeOpenExceptionalTwist
import BiranIINativeOrdinaryMarkedReesWeightedImage
import BiranIINativeGenericPointLineResolution
import BiranIINativeCofinalSiteTensorFrame

/-! On the original first strict surface S0 and the original all-label old weighted line, the actual generic-point resolution stays short exact under the original blowdown u. The actual atlas and line are those of the original gluing; all local frames are on the original D0. -/
namespace BiranII.OriginalFirstPrebaseStrictWeightedResolutionPushforward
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

local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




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


open BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
open BiranII.NativeOldWeightedReesPushforwardExact BiranII.NativeOpenExceptionalTwist
open BiranII.NativeOrdinaryMarkedReesWeightedImage
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeGenericPointLineResolution BiranII.NativeCofinalSiteTensorFrame
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection

theorem actual_original_first_prebase_strict_weighted_resolution_pushforward
    [Fintype ι] [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (w : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι),
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ w i
    let Mpre := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
    ∃ hInt : IsIntegral (Ipre).subscheme,
      let _ : IsIntegral (Ipre).subscheme := hInt
      HasNativeCofinalFrames Mpre ∧
      ((nativeGenericLineResolutionRow Mpre).map (Scheme.Modules.pushforward u)).ShortExact := by
  classical
  intro j u JV Mpre
  let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
  let H := K.comap u
  let D : Y.IdealSheafData := ⨅ i, (p i).ker
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  let R (i : ι) : CommAlgCat.{u} k := CommAlgCat.of k (A i)
  let J (i : ι) : Ideal (R i) := RingHom.ker (AlgHom.toRingHom (ρi i))
  let x (i : ι) (a : Fin 2) : R i := coord i (MvPolynomial.X a)
  obtain ⟨hInt,z,hz⟩ := actual_original_first_prebase_strict_integral_and_off_mark
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
  let _ : IsIntegral (Ipre).subscheme := hInt
  obtain ⟨off,hOff,_hOff,_hRange⟩ := actual_original_first_prebase_strict_native_off_chart
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hChart (i : ι) : ∃ l : Proj (grade (J i)) ⟶ (Ipre).subscheme,
      IsPullback (Proj.toSpecCoeff (R := CommRingCat.of (A i)) (grade (J i))) l (v i) u ∧
      IsOpenImmersion l :=
    actual_original_first_prebase_strict_native_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i (coord i) (hKer i) (hEtale i)
  choose l hCart hOpen using hChart
  let _ : ∀ i, IsOpenImmersion (l i) := hOpen
  obtain ⟨hIdeal,hW,hCov,_hSep⟩ := actual_original_first_strict_marked_centre_cover
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hWset : (W : Set ↥Y) = (⋃ i, Set.range (p i))ᶜ :=
    actual_original_first_prebase_zero_preimage_off_support π p hbase I hI
  have hWne : (D.support.compl : Set ↥Y).Nonempty := by
    refine ⟨u z,?_⟩
    rw [← hW]
    change u z ∈ (W : Set ↥Y)
    rw [hWset]
    exact hz
  let _ : ∀ i, IsClosedImmersion (p i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
  have hMark (i : ι) : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (ρi i))) ≫ v i = p i :=
    original_surface_affine_point_reads_label (v := v i) (p := p i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hReg (i : ι) := actual_original_marked_coordinate_regular_pair (coord i) (ρi i) (hKer i) (hEtale i)
  have hxJ (i : ι) : Ideal.span (Set.range (x i)) = J i := (hKer i).symm
  have hx (i : ι) (a : Fin 2) : x i a ∈ J i := by
    rw [← hxJ i]
    exact Ideal.subset_span ⟨a,rfl⟩
  have hK (i : ι) : K.comap (v i) = Scheme.IdealSheafData.ofIdealTop
      (((J i)^w i).map (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) :=
    actual_native_ordinary_weighted_ideal_own_chart p R v (fun i => ρi i) hMark avoid w i
  have hH (i : ι) : H.comap (l i) = firstNativeExceptionalIdealSheaf (J i)^w i := by
    change (K.comap u).comap (l i) = _
    rw [← Scheme.IdealSheafData.comap_comp,← (hCart i).w,Scheme.IdealSheafData.comap_comp,hK i]
    have hBase : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J i)))).ker =
        Scheme.IdealSheafData.ofIdealTop ((J i).map (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) := by
      rw [Scheme.Hom.ker_Spec_map]
      change Scheme.IdealSheafData.ofIdealTop (((Ideal.Quotient.mk (J i)).ker).map
        (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) = _
      rw [Ideal.mk_ker]
    rw [Ideal.map_pow,Scheme.IdealSheafData.ofIdealTop_pow,← hBase,
      Scheme.IdealSheafData.comap_pow,firstNativeExceptionalIdealSheaf]
  let eH (i : ι) : (Scheme.Modules.pullback (l i)).obj H.sheaf ≅
      Proj.twistingSheaf (grade (J i)) (w i : ℤ) :=
    Classical.choice (actual_native_open_exceptional_power_twist (J i)
      (x i) (hx i) (hxJ i) (l i) H (w i) (hH i))
  obtain ⟨eM⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale Finset.univ w D₀
  have hV : RegularPrincipalAroundEveryPoint JV := actual_original_first_weighted_vertical_global_atlas
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) Finset.univ w
  have hM : HasNativeCofinalFrames Mpre :=
    actual_site_tensor_has_native_cofinal_frames _ _
      (pullback_hasNativeCofinalFrames u D₀ hD₀)
      (pullback_hasNativeCofinalFrames j JV.sheaf (ideal_hasNativeCofinalFrames JV hV))
  let C := nativeGenericLineResolutionRow Mpre
  have hC : C.ShortExact := actual_native_generic_line_resolution_shortExact Mpre hM
  have eC : C.X₁ ≅ siteTensor ((Scheme.Modules.pullback u).obj D₀) H.sheaf := eM
  refine ⟨hInt,hM,?_⟩
  exact actual_native_old_weighted_rees_pushforward_exact u D₀ hD₀ H C hC eC hM
    D hWne W off hOff (fun i => CommRingCat.of (A i)) J x hx hxJ
    (fun i => (hReg i).2.2.1) v l hCart hCov hIdeal w eH

end
end BiranII.OriginalFirstPrebaseStrictWeightedResolutionPushforward
