import EPIPaperIActualOriginalFirstNativeNormalHOneCokernel
import EPIPaperIActualOriginalFirstSexticRestrictionShortExact
import EPI.NormalPrescribe

/-! The real original marked first-order velocity quotient in actual H¹ of
the exact old J line. Its source is the same twenty coordinate velocities
and its quotient is calibrated by the verified old-surface jet cokernel.
This is NOT the assertion that a geometric normal extension of a chosen
disk has this class; that separate geometric identification is required. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.Cusp EPI.Incidence.Image
open EPI.ActualSiteTensorSection BiranII.OriginalTauFirstPlaneLabels BiranII
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix Module
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

theorem actual_original_first_native_normal_velocity
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (e : FieldOfDefinition →+* K) {F : Image.H 3 K} (z : Equation (point e) F) :
    let M := originalFirstNormalWeightedLine K e
    let v := site (point e)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let f := BiranII.atSites (ordersOf J) v (J.1.toNat+1)
    ∃ (eJ : Cohomology M 1 ≃ₗ[K] (BiranII.Targets K (ordersOf J) ⧸ LinearMap.range f))
      (eN : Cohomology M 1 ≃ₗ[K] Coker v J)
      (T : Motion K →ₗ[K] Cohomology M 1)
      (B : Cohomology M 1 ≃ₗ[K] Dual K (Quadratics K)),
      eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v J) ∧
      Module.Finite K (Cohomology M 1) ∧ Module.finrank K (Cohomology M 1) = 3 ∧
      T = eN.symm.toLinearMap.comp (normal v (affine F)) ∧
      Function.Surjective T ∧ Module.finrank K (LinearMap.ker T) = 17 ∧
      (∀ w : Motion K, T w = 0 ↔ sexticLift v (affine F) w) ∧
      (∀ w : Motion K, T w = eJ.symm ((LinearMap.range f).mkQ
        ((packTarget K (ordersOf J)).symm (localJets v J (velocityData (affine F) w))))) ∧
      (∀ (w : Motion K) (g : R K), g ∈ sections v Cusp.quartic →
        ∀ q : Quadratics K, residualRelation (point e) 4 2 1 g q.val →
          B (T w) q = functional e (scale g (velocityData (affine F) w))) := by
  intro M v bOver f
  let _ : (central e).Over (Spec (CommRingCat.of K)) := bOver
  obtain ⟨eJ,eN,hE,_hG,hU⟩ := actual_original_first_native_normal_HOne_cokernel K e J
  obtain ⟨B₀,hB⟩ := quadratic_duality e
  let T : Motion K →ₗ[K] Cohomology M 1 :=
    eN.symm.toLinearMap.comp (normal v (affine F))
  let B : Cohomology M 1 ≃ₗ[K] Dual K (Quadratics K) := eN.trans B₀
  have hR (w : Motion K) : eN (T w) = normal v (affine F) w :=
    eN.apply_symm_apply _
  have hKer : LinearMap.ker T = LinearMap.ker (normal v (affine F)) := by
    ext w
    change T w = 0 ↔ normal v (affine F) w = 0
    constructor
    · intro h
      rw [← hR w,h,map_zero]
    · intro h
      apply eN.injective
      rw [hR w,h,map_zero]
  refine ⟨eJ,eN,T,B,hE,Module.Finite.equiv eN.symm,eN.finrank_eq.trans (j_dim e),
    rfl,?_,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨w,hw⟩ := normal_surjective e z (eN y)
    exact ⟨w,eN.injective ((hR w).trans hw)⟩
  · rw [hKer]
    exact (normal_rank e z).2
  · intro w
    change (w ∈ LinearMap.ker T) ↔ _
    rw [hKer,LinearMap.mem_ker]
    exact sextic_iff.symm
  · intro w
    apply eN.injective
    exact (hR w).trans (hU (velocityData (affine F) w)).symm
  · intro w g hg q hq
    change B₀ (eN (T w)) q = _
    rw [hR w]
    exact hB (velocityData (affine F) w) g hg q hq

end
end EPI.Incidence.Coble.Normal
