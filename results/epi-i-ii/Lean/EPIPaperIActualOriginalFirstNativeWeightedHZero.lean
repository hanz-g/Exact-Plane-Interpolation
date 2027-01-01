import EPIPaperIActualOriginalFirstNativeWeightedGeometry
import EPIPaperIActualOriginalFirstSexticRestrictionShortExact
import BiranIINativeGroundWeightedJetKernelForImage
import BiranIISelectedOriginalWeightedJetSquare
import BiranIIFullRosterJetCokernel
import EPI.NormalDimensions

/-! Actual global sections of the literal original old weighted line.
The genuine direct-image inclusion, the actual homogeneous source
and the original full marked jet map are compared together. The class
J dimension-one result uses the already proved original j_one, not
a fresh numerical computation. No geometric normal extension class
or independent normalization model is introduced. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.FirstNormalNativeWeight EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.ActualSiteTensorSection
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.OriginalTauFirstPlaneLabels BiranII
open BiranII.SelectedOriginalWeightedJetSquare BiranII.NativeGroundWeightedJetKernelForImage
open BiranII.NativeLinearKernelCokernelSquare BiranII.FullRosterJetCokernel
open BiranII.NativeIdealLineMultiplication
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees EPI.PolynomialJet
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

theorem actual_original_first_native_weighted_HZero
    (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K) (a : Div) :
    let p := down (specialList e)
    let Q := (Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) (a.1.toNat : ℤ))
    let H := ExceptionalWeight.weight (specialList e) (ordersOf a)
    let M := siteTensor ((Scheme.Modules.pullback p).obj Q) H.sheaf
    let I := originalFirstBaseWeight (specialList e) (ordersOf a)
    let v := site (point e)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : (Plane K).Over (Spec (CommRingCat.of K)) := ⟨ProjectiveMarks.base K⟩
    let f := atSites (ordersOf a) v (a.1.toNat+1)
    ∃ (eD : (pushforward p).obj M ≅ siteTensor Q I.sheaf)
      (eSource : Lower K (a.1.toNat+1) ≃ₗ[K] Γ(Q,⊤))
      (eB : Γ(M,⊤) ≃ₗ[K] LinearMap.ker f)
      (eP : Γ(M,⊤) ≃ₗ[K] sections v a),
      eP = eB.trans (systemEquiv (ordersOf a) v a.1.toNat) ∧
      (∀ t : Γ(M,⊤),
        (nativeIdealLineMultiplication I Q).app ⊤ (eD.hom.app ⊤ t) = eSource (eB t).val) ∧
      Module.Finite K Γ(M,⊤) ∧ Module.finrank K Γ(M,⊤) = Module.finrank K (sections v a) := by
  intro p Q H M I v bOver eOver f
  let _ : (central e).Over (Spec (CommRingCat.of K)) := bOver
  let _ : (Plane K).Over (Spec (CommRingCat.of K)) := eOver
  let _ : p.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have hSep : Separated (specialList e) := by
    intro i j hij
    have hn : specialList e i ≠ specialList e j := by
      intro h
      exact hij (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
    exact ⟨b,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.symm)⟩
  let w := (tauFirstPlaneIso K).inv
  let _ : IsIso w := inferInstanceAs (IsIso (tauFirstPlaneIso K).inv)
  let m (i : Ten) := markedPoint (specialList e i)
  let s : Finset Ten := Finset.univ
  let n := ordersOf a
  let d := a.1.toNat
  have hGround : w ≫ Proj.toSpecCoeff (R := K)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) = ProjectiveMarks.base K :=
    (actual_original_first_native_tau_plane_mark_readback K (v 0)).1
  have hc (i : Ten) : IsClosedImmersion (m i) := ProjectiveMarks.closed_point (specialList e i)
  have hm (i : Ten) : m i ≫ (w ≫ (tauFirstPlaneIso K).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (v i)))) ≫
        xZeroParameterization K :=
    (actual_original_first_native_tau_plane_mark_readback K (v i)).2
  have hGeom : NativeWeightedSelectedGeometry (family (specialList e)) (ProjectiveMarks.base K)
      p M Q I s (fun i => (m i).ker) n :=
    actual_original_first_native_weighted_geometry K (specialList e) hSep d n
  obtain ⟨eD⟩ := hGeom.lineImage
  obtain ⟨eSource,eTarget,hSq⟩ :=
    actual_selected_original_weighted_jet_square K d w hGround s m v n hc hm
  obtain ⟨e0,hRead⟩ := actual_native_ground_weighted_jet_kernel_for_image K p Q M I
    hGeom.planeFrames eD s (fun i => (m i).ker) n v
    hGeom.idealProduct hGeom.marksDisjoint d eSource eTarget hSq
  let f₀ := atSites (fun i : s => n i.val) (fun i : s => v i.val) (d+1)
  let eR := nativeLinearKernelEquivOfSquare f₀ f (LinearEquiv.refl K (Lower K (d+1)))
    (fullRosterJetTargetsEquiv K n) (actual_full_roster_jet_target_square K n v (d+1))
  let eB := e0.trans eR
  let eP := eB.trans (systemEquiv n v d)
  refine ⟨eD,eSource,eB,eP,rfl,?_,Module.Finite.equiv eB.symm,eP.finrank_eq⟩
  intro t
  have ht : (eB t).val = (e0 t).val := rfl
  exact (hRead t).trans (congrArg eSource ht.symm)

theorem actual_original_first_native_J_HZero_dimension
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    Module.Finite K Γ(originalFirstNormalWeightedLine K e,⊤) ∧
      Module.finrank K Γ(originalFirstNormalWeightedLine K e,⊤) = 1 := by
  intro bOver
  let _ : (central e).Over (Spec (CommRingCat.of K)) := bOver
  obtain ⟨_,_,_,_,_,_,hFin,hRank⟩ := actual_original_first_native_weighted_HZero K e J
  exact ⟨hFin,hRank.trans ((h0_eq (v := site (point e)) (a := J) (by decide)).symm.trans (j_one e))⟩

end
end EPI.Incidence.Coble.Normal
