import EPIPaperIOriginalBinarySignedQuadraticBoundaryCoordinates
import EPIPaperIOriginalBinaryNormalQuadraticBoundarySigned

/-! Paper I Lemma 2.4: on the same actual native normal row, a
nonzero actual unit obstruction class forces the actual twisted
boundary to be nonzero. The actual perfect three-monomial
coordinate pairing and signed LES show that boundary zero would
annihilate all coordinates of the same native class. The prior
native rank-two hyperplane theorem can consume this conclusion
without requiring an extra boundary-nonvanishing premise. -/
namespace EPIPaperI.OriginalBinaryNormalClassBoundaryNonzero
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open EPIPaperI.OriginalBinaryNormalQuadraticBoundarySigned
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_boundary_nonzero_of_obstruction_class_nonzero
    (K : Type u) [Field K] {N : (J K).Modules}
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    originalBinaryNormalObstructionClass K i p hi hN ≠ 0 →
      originalBinaryNormalBoundary K i p hz hS ≠ 0 := by
  intro X overX hη hB
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let η : Cohomology (L K (-4)) 1 := originalBinaryNormalObstructionClass K i p hi hN
  let B : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 :=
    originalBinaryNormalBoundary K i p hz hS
  let e : Cohomology (L K (-4)) 1 ≃ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticBoundaryCoordinatesIso K
  have hη' : η ≠ 0 := hη
  have hB' : B = 0 := hB
  apply hη'
  apply e.injective
  funext j
  let Q := originalBinaryQuadraticMonomialGrade K j
  let μ : Cohomology (L K (-4)) 1 →ₗ[K] Cohomology (L K (-2)) 1 :=
    cohomologyMapBaseLinear K X (signedHomogeneousShift (G K) Q.1 Q.2 (-4)) 1
  let t : Γ(L K 2,⊤) := qSection K Q.1 Q.2
  have hval : e η j = μ η :=
    original_binary_signed_quadratic_boundary_coordinates_iso_apply K η j
  have hnat : μ η = B t :=
    original_binary_normal_quadratic_boundary_signed K i p hi hN hz hS Q.1 Q.2
  have hzero : B t = 0 :=
    congrArg (fun f : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 => f t) hB'
  exact hval.trans (hnat.trans (hzero.trans (congrFun e.map_zero j).symm))

end
end EPIPaperI.OriginalBinaryNormalClassBoundaryNonzero
