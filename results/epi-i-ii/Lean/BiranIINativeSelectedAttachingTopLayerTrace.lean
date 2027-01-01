import BiranIINativeLabelledWeightedAttachingFormSquare
import BiranIISelectedCanonicalWeightedJetTraceSource
import BiranIINativeGroundWeightedJetKernelForImage
import BiranIINativeAttachingTopLayerComparison

/-! Actual map-level identification for the SAME selected marked
vertical component and its SAME canonical attaching line. The actual
native restriction becomes the highest ordered homogeneous layer
of the actual atSites kernel, as a map on all sections. -/
namespace BiranII.NativeSelectedAttachingTopLayerTrace
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.NativeIdealDirectImage BiranII.NativeIdealLineMultiplication
open BiranII.NativeGroundWeightedJetKernelForImage BiranII.NativeLabelledWeightedAttachingFormSquare
open BiranII.SelectedCanonicalWeightedJetTraceSource BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeSelectedAttachingHyperplanePullback BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram BiranII.PolynomialDeletePivot BiranII
open BiranII.NativeAttachingTopLayerComparison
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalLabelledProjectiveSpace
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIOneMarkedRees
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_selected_attaching_top_layer_trace
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (b : B ⟶ E) (w : E ⟶ Proj GP) [IsIso w]
    (hB : b ≫ rE = rB) (hGround : w ≫ Proj.toSpecCoeff (R := k) GP = rE)
    (D H : B.IdealSheafData) (K : E.IdealSheafData) (L : B.Modules)
    (d : ℕ) (eR : D.subscheme ≅ Proj GL)
    (hRead : eR.hom ≫ jL = (D.subschemeι ≫ b) ≫ w)
    (hOff : H.comap D.subschemeι = ⊤)
    (eL : L ≅ siteTensor ((pullback b).obj ((pullback w).obj (Proj.twistingSheaf GP (d : ℤ)))) H.sheaf)
    (eH : (pushforward b).obj H.sheaf ≅ K.sheaf)
    (hH : eH.hom ≫ K.sheafι ≫ nativeStructureDirectImage b = (pushforward b).map H.sheafι)
    {ι : Type v} (s : Finset ι) (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ) (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (hK : K = ∏ a ∈ s, (m a).ker ^ n a)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥E) (((m b).ker).support : Set ↥E))) :
    NativeCanonicalAttachingTopLayerComparison k rB b w D L s p n d := by
  unfold NativeCanonicalAttachingTopLayerComparison
  intro overB
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rE⟩
  let _ : b.IsOver (Spec (CommRingCat.of k)) := ⟨hB⟩
  let iR := D.subschemeι
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨iR ≫ rB⟩
  let _ : iR.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let Rline := Proj GL
  let _ : Rline.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
  have hR : eR.hom ≫ Proj.toSpecCoeff (R := k) GL = iR ≫ rB := calc
    _ = eR.hom ≫ (jL ≫ Proj.toSpecCoeff (R := k) GP) :=
      congrArg (eR.hom ≫ ·) (actual_native_attaching_hyperplane_ground k).symm
    _ = (eR.hom ≫ jL) ≫ Proj.toSpecCoeff (R := k) GP := (Category.assoc _ _ _).symm
    _ = ((iR ≫ b) ≫ w) ≫ Proj.toSpecCoeff (R := k) GP :=
      congrArg (· ≫ Proj.toSpecCoeff (R := k) GP) hRead
    _ = _ := by rw [Category.assoc,hGround,Category.assoc,hB]
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
  let T := Proj.twistingSheaf GP (d : ℤ)
  let T' := Proj.twistingSheaf GL (d : ℤ)
  let Q := (pullback w).obj T
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (a : Option (Fin 2)) : xs a ∈ GP 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a, Proj.basicOpen GP (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top GP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames T := proj_hasNativeCofinalFrames xs hxs hCov (d : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w T hT
  obtain ⟨eD,eTrace,hTrace⟩ :=
    actual_native_labelled_weighted_attaching_form_square k b iR w eR hRead H K L d hOff eL eH hH
  obtain ⟨eSource,eTarget,hSquare⟩ :=
    actual_selected_canonical_weighted_jet_trace_source k d w hGround s m p n hc hm
  obtain ⟨eB,hBval⟩ := actual_native_ground_weighted_jet_kernel_for_image k b Q L K hQ eD
    s (fun a => (m a).ker) n p hK hd d eSource eTarget (fun c => (hSquare c).1)
  let eΓ := nativeActualIsoPullbackGroundSections k eR T'
  let eBin := actualNativeAttachingHomogeneousGroundSections k d
  refine ⟨eR,hR,eTrace,eB,hRead,?_⟩
  intro t
  let c := (eB t).val
  let F := formsOfJetCoefficients d c
  let F' : GP d :=
    ⟨MvPolynomial.rename tauFirstPlaneLabelEquiv.symm F.val,
      (labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm).map_mem F.property⟩
  let F'' : GL d :=
    ⟨polynomialDeletePivot (k := k) (none : Option (Fin 2)) F'.val,
      (projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2))).map_mem F'.property⟩
  have heSource : (nativeIdealLineMultiplication K Q).app ⊤ (eD.hom.app ⊤ t) =
      actualNativePullSection w T ⊤ (Proj.toTwistingSheaf GP (rfl : (d : ℤ) = d) ⊤ F') :=
    (hBval t).trans (hSquare c).2
  have heTrace : eTrace.hom.app ⊤ (actualNativePullSection iR L ⊤ t) =
      eΓ (eBin F'') := hTrace t F' heSource
  have hOut : nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace
      ((nativePushPullLineUnit iR L).app ⊤ t) = F'' := by
    change eBin.symm (eΓ.symm (eTrace.hom.app ⊤ (actualNativePullSection iR L ⊤ t))) = F''
    rw [heTrace,eΓ.symm_apply_apply,eBin.symm_apply_apply]
  exact (congrArg Subtype.val hOut).trans (actual_tau_first_attaching_top_form k d c)

end
end BiranII.NativeSelectedAttachingTopLayerTrace
