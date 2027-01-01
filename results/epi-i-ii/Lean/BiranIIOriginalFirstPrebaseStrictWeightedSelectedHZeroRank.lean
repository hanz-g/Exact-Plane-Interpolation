import BiranIIOriginalFirstPrebaseStrictWeightedHOneComparison
import BiranIIOriginalFirstPrebaseStrictWeightedLineOverBase
import BiranIIOriginalFirstPrebaseStrictWeightedImage
import BiranIINativeWeightedLineDirectImage
import BiranIINativeGroundSectionsKernel
import BiranIINativeIsoGroundGlobalSections
import BiranIIOriginalSecondSelectedStrictWeightedCohomology

namespace BiranII.OriginalFirstPrebaseStrictWeightedSelectedHZeroRank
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


open BiranII.OriginalFirstPrebaseStrictWeightedImage BiranII.NativeWeightedLineDirectImage
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedIdealLineExact
open BiranII.NativeIdealLineMultiplication BiranII.NativeGroundSectionsKernel
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeGroundLineCohomologyComparison
open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- A finite-rank argument on the actual direct image and literal single
    closed evaluation. Abstract away the large Rees expressions only during
    elaboration; the original proof below supplies the exact actual iso. -/
private theorem actualNativeHZeroRankFromDirectImage
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (u : X ⟶ Y) [u.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (D₀ : Y.Modules) (K : Y.IdealSheafData)
    (hD₀ : HasNativeCofinalFrames D₀) (hBase : Module.Finite k Γ(D₀,⊤))
    (eImg : (Scheme.Modules.pushforward u).obj M ≅ siteTensor D₀ K.sheaf) :
    Module.Finite k (Cohomology M 0) ∧
      Module.finrank k (Cohomology M 0) +
        Module.finrank k (LinearMap.range
          (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι D₀))) =
        Module.finrank k (Cohomology D₀ 0) := by
  let _ : Module.Finite k Γ(D₀,⊤) := hBase
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K D₀ hD₀
  let S := ShortComplex.mk (nativeIdealLineMultiplication K D₀)
    (nativePushPullLineUnit K.subschemeι D₀) hz
  obtain ⟨eK,_⟩ := actual_native_ground_sections_kernel k S hS
  let f := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι D₀)
  let e : Cohomology M 0 ≃ₗ[k] LinearMap.ker f :=
    (((cohomologyZeroBaseLinearEquiv k X M).trans
      (nativeActualPushforwardGlobalSectionsEquiv k u M).symm).trans
      (nativeActualModuleIsoGroundSections k eImg)).trans eK
  let eD := cohomologyZeroBaseLinearEquiv k Y D₀
  change Module.Finite k (Cohomology M 0) ∧
    Module.finrank k (Cohomology M 0) + Module.finrank k (LinearMap.range f) =
      Module.finrank k (Cohomology D₀ 0)
  refine ⟨Module.Finite.equiv e.symm,?_⟩
  calc
    _ = Module.finrank k (LinearMap.ker f) + Module.finrank k (LinearMap.range f) :=
      congrArg (fun z : ℕ => z + Module.finrank k (LinearMap.range f)) e.finrank_eq
    _ = Module.finrank k Γ(D₀,⊤) := (Nat.add_comm _ _).trans f.finrank_range_add_finrank_ker
    _ = Module.finrank k (Cohomology D₀ 0) := eD.finrank_eq.symm

theorem actual_original_first_prebase_strict_weighted_selected_HZero_rank
    [Fintype ι] [DecidableEq ι] [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (sV : Finset ι) (nV : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hBase : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Module.Finite k Γ(D₀,⊤))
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
    Module.Finite k (Cohomology N 0) ∧
      Module.finrank k (Cohomology N 0) +
        Module.finrank k (LinearMap.range (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι D₀))) =
        Module.finrank k (Cohomology D₀ 0) := by
  intro j u JV Mpre hC
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : S.Over (Spec (CommRingCat.of k)) := ⟨rS⟩
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  let _ : u.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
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
  obtain ⟨eLine⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale Finset.univ w D₀
  obtain ⟨_hProper,_hη,_hMap,eIdeal,_hIncluded⟩ := actual_original_first_prebase_strict_weighted_image
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale w
  obtain ⟨eImg⟩ := actual_native_weighted_line_direct_image u D₀ (K.comap u) K Mpreall hD₀ eLine eIdeal
  have hRank := actualNativeHZeroRankFromDirectImage k u Mpreall D₀ K hD₀ hBase eImg
  change Module.Finite k (Cohomology Mpreall 0) ∧
    Module.finrank k (Cohomology Mpreall 0) + Module.finrank k (LinearMap.range f) =
      Module.finrank k (Cohomology D₀ 0) at hRank
  rw [← hM] at hRank
  obtain ⟨e⟩ : Nonempty (Cohomology N 0 ≃ₗ[k] Cohomology Mpre 0) := hC 0
  let _ : Module.Finite k (Cohomology Mpre 0) := hRank.1
  exact ⟨Module.Finite.equiv e.symm,
    (congrArg (fun q : ℕ => q + Module.finrank k (LinearMap.range f))
      e.finrank_eq).trans hRank.2⟩

end
end BiranII.OriginalFirstPrebaseStrictWeightedSelectedHZeroRank
