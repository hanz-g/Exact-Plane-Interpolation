import EPIPaperIOriginalBinarySignedQuadraticPairingBijective

/-! The actual perfect multiplication pairing, after choosing a
scalar generator of the original native H¹(O(-2)), identifies
the actual H¹(O(-4)) with the dual of the actual H⁰(O(2)).
The readback is on every literal homogeneous quadratic and every
native obstruction class. This is the linear identification
behind the projective pencil in Paper I Lemma 2.4, independently
of the geometric normal-row realization. -/
namespace EPIPaperI.OriginalBinarySignedQuadraticCohomologyPairing
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (actualOriginalBinaryHomogeneousGroundSections actualOriginalBinaryHomogeneousGroundSections_apply)
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection)
open EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_signed_quadratic_projective_duality (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∃ (s : Cohomology (L K (-2)) 1 ≃ₗ[K] K)
      (D : Cohomology (L K (-4)) 1 ≃ₗ[K] Module.Dual K Γ(L K 2,⊤)),
      ∀ (F : G K 2) (z : Cohomology (L K (-4)) 1),
        D z (qSection K F.val F.property) = s (cohomologyMapBaseLinear K X
          (signedHomogeneousShift (G K) F.val F.property (-4)) 1 z) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let f : G K 2 →ₗ[K] (Cohomology (L K (-4)) 1 →ₗ[K] Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticCohomologyPairing K
  have hf : Function.Bijective f.flip := original_binary_signed_quadratic_pairing_flip_bijective K
  let e : Cohomology (L K (-4)) 1 ≃ₗ[K] (G K 2 →ₗ[K] Cohomology (L K (-2)) 1) :=
    LinearEquiv.ofBijective f.flip hf
  obtain ⟨_,_,⟨s⟩⟩ := original_binary_signed_minus_two_HOne_scalar K
  let g : G K 2 ≃ₗ[K] Γ(L K 2,⊤) := actualOriginalBinaryHomogeneousGroundSections K 2
  let D : Cohomology (L K (-4)) 1 ≃ₗ[K] Module.Dual K Γ(L K 2,⊤) :=
    e.trans (LinearEquiv.arrowCongr g s)
  refine ⟨s,D,?_⟩
  intro F z
  have hF : g F = qSection K F.val F.property :=
    actualOriginalBinaryHomogeneousGroundSections_apply K F
  have hD : D z (g F) = s (e z F) := by
    change (LinearEquiv.arrowCongr g s) (e z) (g F) = _
    rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  have he : e z F = f F z :=
    (congrArg (fun a : G K 2 →ₗ[K] Cohomology (L K (-2)) 1 => a F)
      (LinearEquiv.ofBijective_apply (f := f.flip) (hf := hf) z)).trans
      (LinearMap.flip_apply f F z)
  have hMul : f F z = cohomologyMapBaseLinear K X
      (signedHomogeneousShift (G K) F.val F.property (-4)) 1 z :=
    original_binary_signed_quadratic_cohomology_pairing_apply K F z
  exact (congrArg (D z) hF.symm).trans
    (hD.trans (congrArg s (he.trans hMul)))

end
end EPIPaperI.OriginalBinarySignedQuadraticCohomologyPairing
