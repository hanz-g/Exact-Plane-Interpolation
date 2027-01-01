import EPIPaperIOriginalBinarySignedQuadraticBoundaryCoordinateMap
import EPIPaperIOriginalBinarySignedQuadraticBoundaryWitness
import EPIPaperILinearThreeCoordinateSeparation
import EPIPaperIOriginalBinaryUntwistedEulerCohomologyData

/-! Original exact injectivity, using the actual native common
Euler δ,u witness and the generic finite linear separation.
The original map is already defined and its component
readback checked independently. -/
namespace EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPIPaperI.LinearThreeCoordinateSeparation
open EPIPaperI.OriginalBinaryUntwistedEulerCohomologyData
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_signed_quadratic_boundary_coordinates_injective
    (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Function.Injective (originalBinarySignedQuadraticBoundaryCoordinates K) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let m (j : Fin 3) := cohomologyMapBaseLinear K X
    (signedHomogeneousShift (G K) (originalBinaryQuadraticMonomialGrade K j).1
      (originalBinaryQuadraticMonomialGrade K j).2 (-4)) 1
  obtain ⟨δ,u₀,hAxis,hCross⟩ := original_binary_signed_axis_kernel_cross_witness K
  obtain ⟨hFinO,hRankO⟩ := original_binary_structure_HZero_finite_finrank K
  let _ : Module.Finite K (Cohomology (O K) 0) := hFinO
  have hInj : Function.Injective (LinearMap.pi m) :=
    linear_three_coordinate_injective m δ u₀ hRankO hAxis hCross
  intro z z' hz
  apply hInj
  funext j
  change m j z = m j z'
  calc
    _ = originalBinarySignedQuadraticBoundaryCoordinates K z j :=
      (original_binary_signed_quadratic_boundary_coordinates_apply K z j).symm
    _ = originalBinarySignedQuadraticBoundaryCoordinates K z' j := congrFun hz j
    _ = _ := original_binary_signed_quadratic_boundary_coordinates_apply K z' j

end
end EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
