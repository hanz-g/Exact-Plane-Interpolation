import BiranIIOriginalFirstPrebaseStrictWeightedSelectedHOneDefect
import BiranIIOriginalFirstPrebaseWeightedHigherVanishing

namespace BiranII.OriginalFirstPrebaseStrictWeightedSelectedHigherVanishing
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

open BiranII.OriginalFirstPrebaseWeightedHigherVanishing

theorem actual_original_first_prebase_strict_weighted_selected_higher_zero_iff
    [Fintype ι] [DecidableEq ι] [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (sV : Finset ι) (nV : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    {S : Scheme.{u}} (rS : S ⟶ Spec (CommRingCat.of k)) (N : S.Modules) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ nV i
    let Mpre := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
    GroundLineCohomologyComparison k rS (u ≫ π) N Mpre →
    ∀ d : ℕ, Subsingleton (Cohomology N (d+2)) ↔ Subsingleton (Cohomology D₀ (d+2)) := by
  intro j u JV Mpre hC d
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
  have hHigher := actual_original_first_prebase_weighted_higher_zero_iff
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ w hProper coord hKer hEtale d
  change Subsingleton (Cohomology Mpreall (d+2)) ↔ Subsingleton (Cohomology D₀ (d+2)) at hHigher
  rw [← hM] at hHigher
  obtain ⟨e⟩ : Nonempty (Cohomology N (d+2) ≃ₗ[k] Cohomology Mpre (d+2)) := hC (d+2)
  exact (Equiv.subsingleton_congr e.toEquiv).trans hHigher

end
end BiranII.OriginalFirstPrebaseStrictWeightedSelectedHigherVanishing
