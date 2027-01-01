import BiranIIOriginalOrdinaryPlaneAttachingMarkedRestriction
import BiranIINativeSelectedAttachingDefectComparison
import BiranIINativeRegularIdealSupportOffCenter
import BiranIIOriginalFirstPrebaseStrictWeightedHOneComparison
import BiranIINativeSchemeIsoPullbackCohomology
import BiranIINativeGroundWeightedLineCokernel
import EPISharedNativeOriginalSignedPlaneHOneZero

/-! The actual ordinary marked inner plane: signed beta kernel of the same restriction arrow, actual derived gamma jet cokernel, and the signed attaching codimension. The attaching Cartier divisor lies in the proven identity chart, not an assumed globally flat blowup. -/
namespace BiranII.OriginalOrdinaryPlaneAttachingDefects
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
open BiranII.NativeSelectedVerticalStructure BiranII.NativeIdealDirectImage
open scoped nonZeroDivisors


open BiranII.NativeOrdinaryMarkedReesWeightedImage
open AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

open BiranII.OriginalFirstPrebaseStrictWeightedImage BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
open BiranII.NativeSelectedAttachingTopLayerTrace BiranII.NativeSelectedAttachingClosedIso
open BiranII.NativeAttachingTraceImage BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeRetainedBinaryFormEquiv BiranII.NativeTopJetTraceMotion
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalLabelledProjectiveSpace
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneClosed
open BiranII.WeightedHorizontalComplement BiranII
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open EPI.ActualSiteTensorSection
open scoped BigOperators AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

open BiranII.OriginalOrdinaryPlaneAttachingMarkedRestriction
open BiranII.NativeSelectedAttachingDefectComparison BiranII.NativeSelectedAttachingRankComparison
open BiranII.NativeCanonicalBetaJetComparison BiranII.NativeSelectedAttachingKernelComparison
open BiranII.NativeSelectedAttachingRestrictionKernel BiranII.NativeSelectedAttachingTargetComparison
open BiranII.NativeSelectedWeightedBothDegreeGround BiranII.NativeSelectedAttachingTwistShift
open BiranII.NativeProjectiveHyperplaneIdealFrameFlexible BiranII.NativeProjectiveHyperplaneRegularAtlasFlexible
open BiranII.NativeRegularIdealSupportOffCenter BiranII.RegularPrincipalIdealOpenCover
open BiranII.OriginalFirstPrebaseStrictVerticalIdeal BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.OriginalFirstPrebaseStrictWeightedHOneComparison
open BiranII.NativeGroundWeightedLineCokernel BiranII.SelectedOriginalWeightedJetDefects
open BiranII.NativeSchemeIsoPullbackCohomology BiranII.SelectedOriginalPlaneJetSite
open BiranII.NativeHOneGlobalCokernel BiranII.NativeClosedIdealLineExact
open BiranII.NativeIdealLineMultiplication BiranII.NativeIsoGroundGlobalSections
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIShared.NativeOriginalSignedPlaneHOneZero
def OrdinaryCanonicalAttachingDefects
    (k' : Type u) [Field k'] [Infinite k'] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k')) (b : B ⟶ E)
    (wP : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k'))
    (D : B.IdealSheafData) (L Lminus : B.Modules) {ν : Type w}
    (s : Finset ν) (m : ν → k' × k') (n : ν → ℕ) (d : ℕ) : Prop :=
  let _ : B.Over (Spec (CommRingCat.of k')) := ⟨rB⟩
  let res := nativeActualGroundSectionsMap k' (nativePushPullLineUnit D.subschemeι L)
  let f := atSites (fun a : s => n a.val) (fun a : s => m a.val) (d+1)
  OrdinaryCanonicalAttachingRange k' rB b wP D L s m n d ∧
  Nonempty (Γ(Lminus,⊤) ≃ₗ[k'] LinearMap.ker res) ∧
  (0 < d → Nonempty (LinearMap.ker res ≃ₗ[k'] LinearMap.ker
    (atSites (fun a : s => n a.val) (fun a : s => m a.val) d))) ∧
  (d = 0 → Subsingleton (LinearMap.ker res)) ∧
  Nonempty (Cohomology L 1 ≃ₗ[k'] ((Targets k' (fun a : s => n a.val)) ⧸ LinearMap.range f)) ∧
  Module.Finite k' (Cohomology L 1) ∧
  Module.finrank k' Γ(nativePushPullLine D.subschemeι L,⊤) = d+1 ∧
  (Module.finrank k' (Γ(nativePushPullLine D.subschemeι L,⊤) ⧸ LinearMap.range res) : ℤ) =
    (jetLength (fun a : s => n a.val) : ℤ) - tri d +
      Module.finrank k' Γ(Lminus,⊤) - Module.finrank k' (Cohomology L 1)

theorem actual_original_ordinary_plane_attaching_defects
    [Fintype ι] [IsIntegral Y] [Infinite k] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (wPlane : Y ⟶ Proj GP) [IsIso wPlane]
    (hGround : wPlane ≫ Proj.toSpecCoeff (R := k) GP = π)
    (pointCoords : ι → k × k) (weight : ι → ℕ) (degree : ℕ)
    (hm : ∀ a, p a ≫ (wPlane ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (pointCoords a)))) ≫
        xZeroParameterization k) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι),
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) a).ker).comap proj) ^ weight a
    let D₀ := (Scheme.Modules.pullback wPlane).obj (Proj.twistingSheaf GP (degree : ℤ))
    let Mpre := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
    let D := (((Scheme.Hom.ker jL).comap wPlane).comap u)
    let Dminus := (Scheme.Modules.pullback wPlane).obj
      (Proj.twistingSheaf GP ((degree : ℤ)-1))
    let Mminus := siteTensor ((Scheme.Modules.pullback u).obj Dminus) ((Scheme.Modules.pullback j).obj JV.sheaf)
    OrdinaryCanonicalAttachingDefects k (u ≫ π) u wPlane D Mpre Mminus (Finset.univ : Finset ι) pointCoords weight degree := by
  classical
  intro j u JV D₀ Mpre D Dminus Mminus
  let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), (p a).ker ^ weight a
  let H := K.comap u
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  obtain ⟨off,HO,_hOff,hWset⟩ :=
    actual_original_first_prebase_strict_native_off_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  obtain ⟨_hMarkIdeal,hW,_hCov,_hSep⟩ :=
    actual_original_first_strict_marked_centre_cover
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have hWset' : (W : Set ↥Y) = (⋃ a, Set.range (p a))ᶜ := hWset
  have hW' : W = (⨅ a, (p a).ker).support.compl := hW
  have hHyperInW : (((Scheme.Hom.ker jL).comap wPlane).support : Set ↥Y) ⊆ W := by
    intro x hx
    rw [hWset']
    intro h
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp
      (actual_native_canonical_affine_mark_disjoint_hyperplane wPlane (p a) (pointCoords a) (hm a)) hx ha
  have hOffH : H.comap off = ⊤ := by
    change (K.comap u).comap off = ⊤
    have hOffEq : off ≫ u = W.ι := HO.w.symm.trans (Category.id_comp _)
    rw [← Scheme.IdealSheafData.comap_comp,hOffEq]
    exact original_weighted_ideals_on_center_complement (fun a => (p a).ker)
      (Finset.univ : Finset ι) weight W.ι (by rw [← hW',Scheme.Opens.ι_preimage_self])
  obtain ⟨_hu,_hO,_hMap,eH,_hInc⟩ :=
    actual_original_first_prebase_strict_weighted_image
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale weight
  obtain ⟨eL⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
    (Finset.univ : Finset ι) weight D₀
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  let _ : ∀ a, IsClosedImmersion (p a) := fun a =>
    isClosedImmersion_of_comp_eq_id π (p a) (hbase a)
  have hd : Pairwise (fun a b =>
      Disjoint (((p a).ker).support : Set ↥Y) (((p b).ker).support : Set ↥Y)) := by
    intro a b hab
    rw [Scheme.Hom.support_ker (p a),(p a).isClosedEmbedding.isClosed_range.closure_eq,
      Scheme.Hom.support_ker (p b),(p b).isClosedEmbedding.isClosed_range.closure_eq]
    exact (avoid a b hab.symm).mono_left (owns a)
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  have hRange := actual_original_ordinary_plane_attaching_marked_restriction
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
    wPlane hGround pointCoords weight degree hm
  have hRegY : RegularPrincipalAroundEveryPoint ((nativeHyperplaneIdeal (k := k)
      (none : Option (Fin 2))).comap wPlane) :=
    regular_principal_ideal_of_flat_pullback wPlane _
      (actual_native_hyperplane_regular_atlas (k := k) (none : Option (Fin 2)))
  have hRegD : RegularPrincipalAroundEveryPoint D :=
    actual_regular_principal_pullback_support_on_identity u _ hRegY W off HO hHyperInW
  have hD : (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap (u ≫ wPlane) = D :=
    by rw [Scheme.IdealSheafData.comap_comp]
  obtain ⟨eJ,_⟩ := actual_original_first_prebase_strict_vertical_ideal_module
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale Finset.univ weight
  have hJ := actual_original_first_prebase_strict_weight_ideal_comap
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) Finset.univ weight
  let eV : (Scheme.Modules.pullback j).obj JV.sheaf ≅ H.sheaf :=
    eJ ≪≫ eqToIso (congrArg (fun Q : (Ipre).subscheme.IdealSheafData => Q.sheaf) hJ)
  have hJV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) Finset.univ weight
  have hP := pullback_hasNativeCofinalFrames j JV.sheaf (ideal_hasNativeCofinalFrames JV hJV)
  have hH : HasNativeCofinalFrames H.sheaf := by
    intro U x hx
    obtain ⟨V,hVU,hxV,⟨e⟩⟩ := hP U x hx
    exact ⟨V,hVU,hxV,⟨e ≪≫ (restrictFunctor V.ι).mapIso eV⟩⟩
  let P := OrdinaryCanonicalAttachingRange k (u ≫ π) u wPlane D Mpre
    (Finset.univ : Finset ι) pointCoords weight degree
  have hBoth := actual_native_selected_weighted_both_degree_ground k π (u ≫ π)
    u wPlane H Mpre Finset.univ (fun a => (p a).ker) weight degree rfl K eH rfl hd ⟨eL⟩
  have hBeta := actual_native_canonical_beta_jet_comparison k (u ≫ π) u wPlane H Mpre
    Finset.univ pointCoords weight degree P π hGround p (fun a => inferInstance) hm hBoth hRange
  have hAttach := actual_native_attaching_kernel_comparison k (u ≫ π) u wPlane H D Mpre
    (degree : ℤ) hD hRegD hH eL
  have hRank := actual_native_selected_attaching_rank_comparison k (u ≫ π) u wPlane H D Mpre
    Finset.univ pointCoords weight degree P hBeta hAttach
  have hTarget := actual_native_selected_attaching_target_comparison k (u ≫ π) π u wPlane
    inferInstance rfl hGround D H Mpre degree rfl hH eL W off HO hHyperInW hOffH
  have hDef := actual_native_selected_attaching_defect_comparison k (u ≫ π) u u wPlane wPlane
    H D Mpre Finset.univ pointCoords weight degree P hRank hTarget
  obtain ⟨eMinus⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
    Finset.univ weight Dminus
  let eMinusΓ := nativeActualModuleIsoGroundSections k eMinus
  obtain ⟨eK⟩ := hAttach
  have hD₀ : HasNativeCofinalFrames D₀ := pullback_hasNativeCofinalFrames wPlane _
      (actual_native_labelled_plane_signed_frames k (degree : ℤ))
  obtain ⟨⟨eC⟩,_⟩ := actual_original_first_prebase_strict_weighted_HOne_comparison
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale weight D₀ hD₀
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) k
  let L := Proj.twistingSheaf G (degree : ℤ)
  let a := wPlane ≫ (tauFirstPlaneIso k).hom
  let _ : IsIso a := by dsimp only [a]; infer_instance
  let e := asIso a
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨by
    change (wPlane ≫ (tauFirstPlaneIso k).hom) ≫ Proj.toSpecCoeff (R := k) G = π
    rw [Category.assoc,tau_first_plane_iso_over_ground,hGround]⟩
  obtain ⟨eQ⟩ := actual_selected_original_tau_first_line_iso k degree wPlane
  let eD := nativeSchemeIsoPullbackCohomologyEquiv k e L D₀ eQ.symm 1
  have hZero : Subsingleton (Cohomology D₀ 1) := by
    let _ : Subsingleton (Cohomology L 1) := actual_original_signed_plane_HOne_zero k (degree : ℤ)
    exact ⟨fun x y => eD.injective (Subsingleton.elim _ _)⟩
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K D₀ hD₀
  let S := ShortComplex.mk (nativeIdealLineMultiplication K D₀)
    (nativePushPullLineUnit K.subschemeι D₀) hz
  let eClosed := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS hZero
  obtain ⟨eCRT⟩ := actual_native_ground_weighted_line_cokernel k Finset.univ
    (fun a => (p a).ker) weight K rfl hd D₀ hD₀
  obtain ⟨_,⟨eJet⟩⟩ := actual_selected_original_weighted_jet_defects k degree wPlane hGround
    Finset.univ p pointCoords weight (fun a => inferInstance) hm
  let eGamma := eC.trans (eClosed.symm.trans (eCRT.trans eJet))
  let _ : Module.Finite k (Targets k (fun a : (Finset.univ : Finset ι) => weight a.val)) :=
    Module.Finite.equiv (EPIShared.ActualAtSitesMatrix.packTarget k
      (fun a : (Finset.univ : Finset ι) => weight a.val)).symm
  unfold NativeAttachingJetDefectComparison at hDef
  obtain ⟨hR,hPos,hNeg,_hRank,hFin,hCodim⟩ := hDef
  unfold OrdinaryCanonicalAttachingDefects
  refine ⟨hR,⟨eMinusΓ.trans eK⟩,hPos,hNeg,⟨eGamma⟩,Module.Finite.equiv eGamma.symm,hFin,?_⟩
  rw [eMinusΓ.finrank_eq,eGamma.finrank_eq]
  exact hCodim

end
end BiranII.OriginalOrdinaryPlaneAttachingDefects
