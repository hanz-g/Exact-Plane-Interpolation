import BiranIIOriginalFirstPrebaseStrictWeightedImage
import BiranIIOriginalFirstPrebaseStrictWeightedLineOverBase
import BiranIINativeSelectedAttachingTopLayerTrace
import BiranIINativeSelectedAttachingClosedIso
import BiranIINativeAttachingTraceImage
import BiranIIWeightedHorizontalComplement
import EPIActualPolynomialPlaneRationalMarks

/-! Actual ordinary first strict plane blowup with the exact original affine marks: canonical retained attaching line, actual native weighted sections and restriction map to ordered binary top coefficients. No selected-model substitution or extra off-chart assumption. -/
namespace BiranII.OriginalOrdinaryPlaneAttachingMarkedRestriction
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

theorem actual_native_canonical_affine_mark_disjoint_hyperplane
    {k' : Type u} [Field k'] {Y' : Scheme.{u}}
    (wPlane : Y' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k'))
    (m : Spec (CommRingCat.of k') ⟶ Y') (pointCoords : k' × k')
    (hm : m ≫ (wPlane ≫ (tauFirstPlaneIso k').hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate pointCoords))) ≫
        xZeroParameterization k') :
    Disjoint ((((projectiveLabelledHyperplane (k := k') (none : Option (Fin 2))).ker).comap
      wPlane).support : Set ↥Y') (Set.range m) := by
  let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k'
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) k'
  let ρ := labelledProjectiveRename k' tauFirstPlaneLabelEquiv.symm
  have hsurj : Function.Surjective ρ :=
    (MvPolynomial.renameEquiv k' tauFirstPlaneLabelEquiv.symm).surjective
  let hp : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map ρ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ρ hsurj
  have hMap : (tauFirstPlaneIso k').hom = Proj.map ρ hp :=
    labelled_projective_iso_hom k' tauFirstPlaneLabelEquiv hp
  have hρ : ρ (MvPolynomial.X (0 : Fin 3)) =
      (MvPolynomial.X none : MvPolynomial (Option (Fin 2)) k') := by
    change MvPolynomial.rename tauFirstPlaneLabelEquiv.symm (MvPolynomial.X (0 : Fin 3)) = _
    rw [MvPolynomial.rename_X, ← tau_first_plane_parameter, Equiv.symm_apply_apply]
  have hOpen : (tauFirstPlaneIso k').hom ⁻¹ᵁ (Proj.basicOpen G (MvPolynomial.X (0 : Fin 3))) =
      Proj.basicOpen H (MvPolynomial.X none) := by
    rw [hMap,Proj.map_preimage_basicOpen,hρ]
  have hMarkOpen (z : ↥(Spec (CommRingCat.of k'))) :
      wPlane (m z) ∈ Proj.basicOpen H (MvPolynomial.X none) := by
    rw [← hOpen]
    change (m ≫ (wPlane ≫ (tauFirstPlaneIso k').hom)) z ∈
      Proj.basicOpen G (MvPolynomial.X (0 : Fin 3))
    rw [hm]
    change (xZeroParameterization k')
      ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate pointCoords)))) z) ∈ XZeroOpen k'
    exact (top_le_xZeroParameterization_preimage k') (by trivial)
  let j := projectiveLabelledHyperplane (k := k') (none : Option (Fin 2))
  let _ : IsClosedImmersion j := projective_labelled_hyperplane_isClosedImmersion (k := k') (none : Option (Fin 2))
  apply Set.disjoint_left.mpr
  intro y hy hmy
  obtain ⟨z,rfl⟩ := hmy
  change m z ∈ ((j.ker.comap wPlane).support : Set ↥Y') at hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  change wPlane (m z) ∈ (j.ker.support : Set ↥(Proj H)) at hy
  rw [Scheme.Hom.support_ker j,j.isClosedEmbedding.isClosed_range.closure_eq] at hy
  obtain ⟨x,hx⟩ := hy
  have hxOpen := hMarkOpen z
  rw [← hx] at hxOpen
  have hBot : x ∈ j ⁻¹ᵁ (Proj.basicOpen H (MvPolynomial.X none)) := hxOpen
  rw [show j ⁻¹ᵁ (Proj.basicOpen H (MvPolynomial.X none)) = ⊥ from
    projective_labelled_hyperplane_preimage_X_zero (k := k') (none : Option (Fin 2))] at hBot
  exact hBot

def OrdinaryCanonicalAttachingRange
    (k' : Type u) [Field k'] [Infinite k'] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k')) (b : B ⟶ E)
    (wP : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k'))
    (D : B.IdealSheafData) (L : B.Modules) {ν : Type w}
    (s : Finset ν) (m : ν → k' × k') (n : ν → ℕ) (d : ℕ) : Prop :=
  let _ : B.Over (Spec (CommRingCat.of k')) := ⟨rB⟩
  let res := nativeActualGroundSectionsMap k' (nativePushPullLineUnit D.subschemeι L)
  let f := topJetTrace (fun a : s => n a.val) (fun a : s => m a.val) d
  ∃ (eR : D.subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k'))
    (hR : eR.hom ≫ Proj.toSpecCoeff (R := k') (MvPolynomial.homogeneousSubmodule
      {a : Option (Fin 2) // a ≠ none} k') = D.subschemeι ≫ rB)
    (eTrace : (Scheme.Modules.pullback D.subschemeι).obj L ≅ (Scheme.Modules.pullback eR.hom).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k') (d : ℤ)))
    (eB : Γ(L,⊤) ≃ₗ[k'] LinearMap.ker
      (atSites (fun a : s => n a.val) (fun a : s => m a.val) (d+1))),
    eR.hom ≫ projectiveLabelledHyperplane (k := k') (none : Option (Fin 2)) =
      (D.subschemeι ≫ b) ≫ wP ∧
    let eS := (nativeAttachingPulledLineCoefficientIso k' rB D L d eR hR eTrace).trans
      (nativeRetainedBinaryFormEquiv k' d).symm
    (∀ t : Γ(L,⊤), eS (res t) = f (eB t)) ∧
    (LinearMap.range res).map eS.toLinearMap = LinearMap.range f


theorem actual_original_ordinary_plane_attaching_marked_restriction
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
    OrdinaryCanonicalAttachingRange k (u ≫ π) u wPlane D Mpre (Finset.univ : Finset ι) pointCoords weight degree := by
  classical
  intro j u JV D₀ Mpre D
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
  obtain ⟨_hu,_hO,_hMap,eH,hInc⟩ :=
    actual_original_first_prebase_strict_weighted_image
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale weight
  obtain ⟨eL⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
    (Finset.univ : Finset ι) weight D₀
  obtain ⟨eR,hRead,hOffR⟩ :=
    actual_native_selected_attaching_closed_iso k u wPlane D H rfl W off HO hHyperInW hOffH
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
  have hTop := actual_native_selected_attaching_top_layer_trace k (u ≫ π) π u wPlane
    rfl hGround D H K Mpre degree eR hRead hOffR eL eH hInc
    (Finset.univ : Finset ι) p pointCoords weight (fun a => inferInstance) hm rfl hd
  unfold OrdinaryCanonicalAttachingRange
  exact actual_native_attaching_trace_image k (u ≫ π) u wPlane D Mpre
    (Finset.univ : Finset ι) pointCoords weight degree hTop

end
end BiranII.OriginalOrdinaryPlaneAttachingMarkedRestriction
