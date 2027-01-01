import EPIPaperIOriginalBinaryQuadraticMonomialPencil
import EPIProjSignedHomogeneousShift
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-! The original actual signed cohomology coordinate map and its
literal component readback. Keep this declaration separate so the
native proof of injectivity and the rank comparison need not
re-elaborate its dependent Proj/cohomology expression. -/
namespace EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

def originalBinarySignedQuadraticBoundaryCoordinates (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Cohomology (L K (-4)) 1 →ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  exact LinearMap.pi (fun j : Fin 3 => cohomologyMapBaseLinear K X
    (signedHomogeneousShift (G K) (originalBinaryQuadraticMonomialGrade K j).1
      (originalBinaryQuadraticMonomialGrade K j).2 (-4)) 1)


theorem original_binary_signed_quadratic_boundary_coordinates_apply (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ (z : Cohomology (L K (-4)) 1) (j : Fin 3),
      originalBinarySignedQuadraticBoundaryCoordinates K z j =
        cohomologyMapBaseLinear K X
          (signedHomogeneousShift (G K) (originalBinaryQuadraticMonomialGrade K j).1
            (originalBinaryQuadraticMonomialGrade K j).2 (-4)) 1 z := by
  intro X overX z j
  rfl

end
end EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
