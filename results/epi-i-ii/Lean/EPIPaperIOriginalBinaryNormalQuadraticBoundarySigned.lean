import EPIPaperIOriginalBinaryQuadraticObstructionMapSigned
import EPIPaperIOriginalBinaryNormalQuadraticBoundaryNaturality

/-! Paper I, Lemma 2.4: the actual native connecting homomorphism on a quadratic section is
multiplication of the same actual untwisted normal obstruction class by that homogeneous
quadratic. This uses native LES naturality and the actual signed twist multiplication, not an
abstract duality pairing. -/
namespace EPIPaperI.OriginalBinaryNormalQuadraticBoundarySigned
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open EPIPaperI.OriginalBinaryQuadraticObstructionMapSigned
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_quadratic_boundary_signed
    (K : Type u) [Field K] {N : (J K).Modules}
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact)
    (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    cohomologyMapBaseLinear K X (signedHomogeneousShift (G K) Q hQ (-4)) 1
        (originalBinaryNormalObstructionClass K i p hi hN) =
      originalBinaryNormalBoundary K i p hz hS (qSection K Q hQ) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let η : Cohomology (L K (-4)) 1 := originalBinaryNormalObstructionClass K i p hi hN
  let a : L K (-4) ⟶ L K (-2) := originalBinaryQuadraticObstructionMap K Q hQ
  let b : L K (-4) ⟶ L K (-2) := signedHomogeneousShift (G K) Q hQ (-4)
  have hMap : a = b := original_binary_quadratic_obstruction_map_signed K Q hQ
  have hNat : cohomologyMapBaseLinear K X a 1 η =
      originalBinaryNormalBoundary K i p hz hS (qSection K Q hQ) :=
    original_binary_normal_quadratic_boundary_naturality K i p hi hN hz hS Q hQ
  change cohomologyMapBaseLinear K X b 1 η = _
  exact (congrArg (fun g : L K (-4) ⟶ L K (-2) =>
    cohomologyMapBaseLinear K X g 1 η) hMap).symm.trans hNat

end
end EPIPaperI.OriginalBinaryNormalQuadraticBoundarySigned
