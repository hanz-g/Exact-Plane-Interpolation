import EPIPaperIOriginalBinaryNormalProjectiveClassBoundary

/-! Same actual normal rows and same native projective obstruction
class. The exact native twisted section-image is the same for the
two rows: scalar multiplication by a nonzero scalar preserves the
kernel of the actual connecting map, and actual LES exactness
identifies each of those kernels with its true quotient image. -/
namespace EPIPaperI.OriginalBinaryNormalProjectiveClassBoundary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u


theorem original_binary_normal_section_image_projective_class
    (K : Type u) [Field K] {N M : (J K).Modules}
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact)
    (j : L K (-4) ⟶ M) (q : M ⟶ O K)
    (hj : j ≫ q = 0) (hM : (ShortComplex.mk j q hj).ShortExact)
    (hw : actualTwistedNormalLeft K j ≫ actualTwistedQuotient K q = 0)
    (hT : (ShortComplex.mk (actualTwistedNormalLeft K j)
      (actualTwistedQuotient K q) hw).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ c : K,
      originalBinaryNormalObstructionClass K i p hi hN =
        c • originalBinaryNormalObstructionClass K j q hj hM →
      c ≠ 0 →
      (nativeActualGroundSectionsMap K (actualTwistedQuotient K p)).range =
        (nativeActualGroundSectionsMap K (actualTwistedQuotient K q)).range := by
  intro X overX c hClass hc
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let BN : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 :=
    originalBinaryNormalBoundary K i p hz hS
  let BM : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 :=
    originalBinaryNormalBoundary K j q hw hT
  let FN := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
  let FM := nativeActualGroundSectionsMap K (actualTwistedQuotient K q)
  have hScale : BN = c • BM :=
    original_binary_normal_boundary_projective_scaling K i p hi hN hz hS
      j q hj hM hw hT c hClass
  have hKer : BN.ker = BM.ker :=
    (congrArg (fun b : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 => b.ker)
      hScale).trans (LinearMap.ker_smul BM c hc)
  have hExN : Function.Exact FN BN := original_binary_normal_boundary_exact K i p hz hS
  have hExM : Function.Exact FM BM := original_binary_normal_boundary_exact K j q hw hT
  have hRangeN : FN.range = BN.ker := hExN.linearMap_ker_eq.symm
  have hRangeM : FM.range = BM.ker := hExM.linearMap_ker_eq.symm
  exact hRangeN.trans (hKer.trans hRangeM.symm)

end
end EPIPaperI.OriginalBinaryNormalProjectiveClassBoundary
