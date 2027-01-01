import BiranIIOriginalFirstPrebaseStrictWeightedHOneDefect
import BiranIIOriginalSecondSelectedStrictWeightedCohomology

namespace BiranII.OriginalFirstPrebaseStrictWeightedSelectedHOneDefect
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

open BiranII.OriginalFirstPrebaseStrictWeightedHOneComparison
open BiranII.OriginalMarkedWeightedJetSectionsFinite
open BiranII.OriginalMarkedWeightedHigherCohomology
open BiranII.NativeClosedWeightedLineHOneDefect
open BiranII.NativePushforwardGlobalSectionsCokernel

open BiranII.OriginalFirstPrebaseStrictWeightedHOneDefect BiranII.NativeGroundLineCohomologyComparison

theorem actual_original_first_prebase_strict_weighted_selected_HOne_defect
    [Fintype ι] [DecidableEq ι] [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (sV : Finset ι) (nV : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hBase : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Module.Finite k (Cohomology D₀ 1))
    {S : Scheme.{u}} (rS : S ⟶ Spec (CommRingCat.of k)) (N : S.Modules) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ nV i
    let Mpre := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
    GroundLineCohomologyComparison k rS (u ≫ π) N Mpre →
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : S.Over (Spec (CommRingCat.of k)) := ⟨rS⟩
    let w : ι → ℕ := fun i => if i ∈ sV then nV i else 0
    let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
    Module.Finite k (Cohomology N 1) ∧
      Module.finrank k (Cohomology N 1) +
        Module.finrank k (LinearMap.range (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι D₀))) =
        Module.finrank k (Cohomology D₀ 1) + BiranII.jetLength w := by
  intro j u JV Mpre hC
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : S.Over (Spec (CommRingCat.of k)) := ⟨rS⟩
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  let w : ι → ℕ := fun i => if i ∈ sV then nV i else 0
  let F : ι → (Zb).IdealSheafData := fun i =>
    ((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj
  let JVall : (Zb).IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), F i ^ w i
  have hJV : JV = JVall := by
    change (∏ i ∈ sV, F i ^ nV i) = ∏ i ∈ (Finset.univ : Finset ι), F i ^ w i
    calc
      _ = ∏ i ∈ sV, F i ^ w i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [show w i = nV i from ite_eq_left hi]
      _ = _ := by
        apply Finset.prod_subset (Finset.subset_univ sV)
        intro i _ hi
        rw [show w i = 0 from ite_eq_right hi, pow_zero]
  let Mpreall := siteTensor ((Scheme.Modules.pullback u).obj D₀)
    ((Scheme.Modules.pullback j).obj JVall.sheaf)
  have hM : Mpre = Mpreall :=
    congrArg (fun H : (Zb).IdealSheafData =>
      siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj H.sheaf)) hJV
  let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
  let f := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι D₀)
  have hRank := actual_original_first_prebase_strict_weighted_HOne_defect
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale w D₀ hD₀ hBase
  change Module.Finite k (Cohomology Mpreall 1) ∧
    Module.finrank k (Cohomology Mpreall 1) + Module.finrank k (LinearMap.range f) =
      Module.finrank k (Cohomology D₀ 1) + BiranII.jetLength w at hRank
  rw [← hM] at hRank
  obtain ⟨e⟩ : Nonempty (Cohomology N 1 ≃ₗ[k] Cohomology Mpre 1) := hC 1
  let _ : Module.Finite k (Cohomology Mpre 1) := hRank.1
  exact ⟨Module.Finite.equiv e.symm,
    (congrArg (fun q : ℕ => q + Module.finrank k (LinearMap.range f))
      e.finrank_eq).trans hRank.2⟩

end
end BiranII.OriginalFirstPrebaseStrictWeightedSelectedHOneDefect
