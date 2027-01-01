import EPIPaperIOriginalBinaryEulerSignedAxisKernel
import EPIPaperIOriginalBinaryExplicitAxisEulerCross

/-! A single actual native Euler connecting-map witness for the
common kernel of the two axis multiplications and the nonzero
cross on its unit image. The two properties use exactly the same
original Euler hN, not separately chosen maps. This separates the
dependent witness construction from the finite linear algebra. -/
namespace EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPIPaperI.OriginalBinaryEulerSignedAxisKernel
open EPIPaperI.OriginalBinaryExplicitAxisEulerCross
open EPI.ProjSignedHomogeneousShift
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_signed_axis_kernel_cross_witness (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    let m (j : Fin 3) := cohomologyMapBaseLinear K X
      (signedHomogeneousShift (G K) (originalBinaryQuadraticMonomialGrade K j).1
        (originalBinaryQuadraticMonomialGrade K j).2 (-4)) 1
    ∃ (δ : Cohomology (O K) 0 →ₗ[K] Cohomology (L K (-4)) 1)
      (u₀ : Cohomology (O K) 0),
      (∀ z : Cohomology (L K (-4)) 1,
        (m 0 z = 0 ∧ m 2 z = 0) ↔ ∃ y : Cohomology (O K) 0, δ y = z) ∧
      m 1 (δ u₀) ≠ 0 := by
  intro X overX m
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let Q (j : Fin 3) := originalBinaryQuadraticMonomialGrade K j
  obtain ⟨hi,hN,hCross⟩ := original_binary_explicit_axis_euler_cross_nonzero K
  let δ₀ := cohomologyδBaseLinear K X hN 0 1 rfl
  let u₀ : Cohomology (O K) 0 :=
    (cohomologyZeroBaseLinearEquiv K X (O K)).symm ((O K).unitHomEquivTop (𝟙 (O K)))
  refine ⟨δ₀,u₀,?_,hCross⟩
  intro z
  exact original_binary_euler_signed_axis_kernel K
    (Q 0).1 (Q 2).1 (Q 0).2 (Q 2).2 hi hN z

end
end EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
