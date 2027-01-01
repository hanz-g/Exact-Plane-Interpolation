import BiranIIOriginalFirstPrebaseStrictWeightedResolutionPushforward
import BiranIIOriginalFirstPrebaseUntwistedDirectImage
import BiranIINativeSelectedVerticalPrincipalAcyclicBasis
import BiranIINativeLocalAcyclicPushforwardVanishing
import BiranIINativeAffineAcyclicChartPullbackAllDegree
import EPIActualPullbackOpenFrame
import Mathlib.AlgebraicGeometry.Noetherian

/-! The actual original first strict surface, zero-weight actual pulled line and all-degree ground-linear cohomology equivalence, comparing with the exact actual base line via the genuine acyclic marked/off-center basis. No new hypothesis: proper original Pu over Spec(k[T]) gives actual local Noetherianity. No weighted exceptional proof repeated. -/
namespace BiranII.OriginalFirstPrebaseUntwistedCohomologyAllDegree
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

open BiranII.NativeSelectedVerticalPrincipalAcyclicBasis
open BiranII.OriginalFirstPrebaseUntwistedDirectImage
open BiranII.NativeLocalAcyclicPushforwardVanishing
open TauCeti.AlgebraicGeometry.Scheme.Modules

theorem actual_original_first_prebase_untwisted_cohomology_all_degree
    [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (d : ℕ) :
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    Nonempty (Cohomology ((Scheme.Modules.pullback u).obj D₀) d ≃ₗ[k] Cohomology D₀ d) := by
  classical
  intro u
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  let _ : u.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let D : Y.IdealSheafData := ⨅ i, (p i).ker
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  let R (i : ι) : CommAlgCat.{u} k := CommAlgCat.of k (A i)
  let J (i : ι) : Ideal (R i) := RingHom.ker (AlgHom.toRingHom (ρi i))
  let x (i : ι) (a : Fin 2) : R i := coord i (MvPolynomial.X a)
  obtain ⟨hInt,z,hz⟩ := actual_original_first_prebase_strict_integral_and_off_mark
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
  let _ : IsIntegral (Ipre).subscheme := hInt
  let _ : IsProper Pu := hProper
  let _ : IsLocallyNoetherian Zb := LocallyOfFiniteType.isLocallyNoetherian Pu
  let _ : IsLocallyNoetherian (Ipre).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Ipre).subschemeι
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
  have hReg (i : ι) := actual_original_marked_coordinate_regular_pair (coord i) (ρi i) (hKer i) (hEtale i)
  have hxJ (i : ι) : Ideal.span (Set.range (x i)) = J i := (hKer i).symm
  have hx (i : ι) (a : Fin 2) : x i a ∈ J i := by
    rw [← hxJ i]
    exact Ideal.subset_span ⟨a,rfl⟩
  let X := (Ipre).subscheme
  let OY := SheafOfModules.unit Y.ringCatSheaf
  let OX := SheafOfModules.unit X.ringCatSheaf
  let L := (Scheme.Modules.pullback u).obj D₀
  have hM : HasNativeCofinalFrames L := pullback_hasNativeCofinalFrames u D₀ hD₀
  let eL : L ≅ siteTensor ((Scheme.Modules.pullback u).obj OY) (siteTensor OX L) :=
    (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf L).symm ≪≫
      (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf (siteTensor OX L)).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
        (N := siteTensor OX L) (EPI.ActualPullbackOpenFrame.pullbackUnitIso u).symm
  let eM : L ≅ (Scheme.Modules.pullback (𝟙 X)).obj L :=
    ((Scheme.Modules.pullbackId X).app L).symm
  let eH (i : ι) : (Scheme.Modules.pullback (l i)).obj
      ((Scheme.Modules.pullback (𝟙 X)).obj OX) ≅
      Proj.twistingSheaf (grade (J i)) (0 : ℤ) :=
    (Scheme.Modules.pullback (l i)).mapIso ((Scheme.Modules.pullbackId X).app OX) ≪≫
      EPI.ActualPullbackOpenFrame.pullbackUnitIso (l i) ≪≫
      Proj.unitIsoTwistingSheafZero (grade (J i))
  let F := {U : Y.Opens // Nonempty
    (SheafOfModules.unit U.toScheme.ringCatSheaf ≅ D₀.restrict U.ι)}
  let Q : F → Y.Opens := fun a => a.val
  have hQ : (⨆ i, Q i) = ⊤ := by
    apply top_unique
    intro y _hy
    obtain ⟨U,_hU,hy,he⟩ := hD₀ ⊤ y (Opens.mem_top y)
    exact Opens.mem_iSup.mpr ⟨⟨U,he⟩,hy⟩
  let eT (a : F) : SheafOfModules.unit (Q a).toScheme.ringCatSheaf ≅ D₀.restrict (Q a).ι :=
    Classical.choice a.property
  obtain ⟨E,_hAff,_hPt,_hCov,hBasis,hAcyc⟩ :=
    actual_selected_vertical_native_principal_acyclic_basis u (𝟙 X) u u (𝟙 Y)
      (Category.id_comp u) OY OX L D₀ (Iso.refl OY) eL L eM hM D hWne W off hOff
      (fun i => CommRingCat.of (A i)) J x hx hxJ (fun i => (hReg i).2.2.1)
      v l hCart hCov hIdeal (fun _ => (0 : ℕ)) eH Q hQ eT
  let V : (Σ y : Y, Γ(Y,E y)) → Y.Opens := fun a => Y.basicOpen a.2
  obtain ⟨eImg⟩ := actual_original_first_prebase_untwisted_direct_image
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
    (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    hProper coord hKer hEtale D₀ hD₀
  exact BiranII.NativeAffineAcyclicChartPullbackAllDegree.actual_native_ring_acyclic_basis_all_degree_comparison
    k u L D₀ V hBasis hAcyc eImg d

end
end BiranII.OriginalFirstPrebaseUntwistedCohomologyAllDegree
