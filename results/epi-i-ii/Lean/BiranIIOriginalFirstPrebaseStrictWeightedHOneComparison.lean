import BiranIIOriginalFirstPrebaseStrictWeightedResolutionPushforward
import BiranIIOriginalFirstPrebaseStrictWeightedImage
import BiranIINativeWeightedLineDirectImage
import BiranIINativeOldWeightedHOneTransfer

/-! Genuine H¹ comparison of the actual original strict weighted old line Mpre to the actual marked ideal tensor on original Y; finite H¹ follows from finite genuine thick-mark evaluation and finite H¹ of original D₀. No claim of D₀ acyclicity. -/
namespace BiranII.OriginalFirstPrebaseStrictWeightedHOneComparison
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


open BiranII.OriginalFirstPrebaseStrictWeightedResolutionPushforward
open BiranII.OriginalFirstPrebaseStrictWeightedImage BiranII.NativeWeightedLineDirectImage
open BiranII.NativeOldWeightedHOneTransfer BiranII.NativeClosedLineDiagram
open TauCeti.AlgebraicGeometry.Scheme.Modules

theorem actual_original_first_prebase_strict_weighted_HOne_comparison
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
    let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
    let Mpre := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    Nonempty (Cohomology Mpre 1 ≃ₗ[k] Cohomology (siteTensor D₀ K.sheaf) 1) ∧
      (Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤) →
        FiniteDimensional k (Cohomology D₀ 1) →
        FiniteDimensional k (Cohomology Mpre 1)) := by
  intro j u JV K Mpre overY overS
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := overS
  let _ : u.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  obtain ⟨hInt,hM,hP⟩ := actual_original_first_prebase_strict_weighted_resolution_pushforward
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale w D₀ hD₀
  let _ : IsIntegral (Ipre).subscheme := hInt
  obtain ⟨eLine⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale Finset.univ w D₀
  obtain ⟨_hProper,_hη,_hMap,eIdeal,_hIncluded⟩ := actual_original_first_prebase_strict_weighted_image
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale w
  obtain ⟨eImg⟩ := actual_native_weighted_line_direct_image
    u D₀ (K.comap u) K Mpre hD₀ eLine eIdeal
  obtain ⟨e⟩ := actual_native_generic_resolution_HOne_pushforward
    k u Mpre (siteTensor D₀ K.sheaf) hM hP eImg
  refine ⟨⟨e⟩,?_⟩
  intro hJet hOld
  let _ : Module.Finite k (Cohomology (siteTensor D₀ K.sheaf) 1) :=
    actual_native_closed_weighted_line_HOne_finite k K D₀ hD₀ hJet hOld
  exact Module.Finite.equiv e.symm

end
end BiranII.OriginalFirstPrebaseStrictWeightedHOneComparison
