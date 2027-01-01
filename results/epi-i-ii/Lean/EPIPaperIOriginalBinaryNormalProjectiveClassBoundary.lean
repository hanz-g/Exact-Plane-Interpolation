import EPIPaperIOriginalBinaryNormalQuadraticBoundarySigned
import EPIPaperIOriginalBinaryPolynomialTwistingGlobalSurjectivity

/-! The original normal pencil, Paper I, Lemma 2.4. For two actual native short exact normal
rows on the same literal binary Proj, equality of their native unit obstruction classes up to a
scalar implies the same scalar relation between their actual twisted connecting maps. Use the
signed LES naturality on each literal quadratic and the actual canonical degree-two global
section surjectivity. No geometric class identification or construction of a transverse disk
assumed as a theorem. -/
namespace EPIPaperI.OriginalBinaryNormalProjectiveClassBoundary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open EPIPaperI.OriginalBinaryNormalQuadraticBoundarySigned
open EPIPaperI.OriginalBinaryPolynomialTwisting (globalToTwistingSheaf_surjective)
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_boundary_projective_scaling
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
      originalBinaryNormalBoundary K i p hz hS =
        c • originalBinaryNormalBoundary K j q hw hT := by
  intro X overX c hClass
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let ηN : Cohomology (L K (-4)) 1 :=
    originalBinaryNormalObstructionClass K i p hi hN
  let ηM : Cohomology (L K (-4)) 1 :=
    originalBinaryNormalObstructionClass K j q hj hM
  let BN : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 :=
    originalBinaryNormalBoundary K i p hz hS
  let BM : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 :=
    originalBinaryNormalBoundary K j q hw hT
  have hη : ηN = c • ηM := hClass
  change BN = c • BM
  apply LinearMap.ext
  intro s
  obtain ⟨Q,hQ⟩ := globalToTwistingSheaf_surjective K 2 s
  let t : Γ(L K 2,⊤) := qSection K Q.1 Q.2
  have ht : t = s := hQ
  let μ : Cohomology (L K (-4)) 1 →ₗ[K] Cohomology (L K (-2)) 1 :=
    cohomologyMapBaseLinear K X (signedHomogeneousShift (G K) Q.1 Q.2 (-4)) 1
  have h₁ : μ ηN = BN t :=
    original_binary_normal_quadratic_boundary_signed K i p hi hN hz hS Q.1 Q.2
  have h₂ : μ ηM = BM t :=
    original_binary_normal_quadratic_boundary_signed K j q hj hM hw hT Q.1 Q.2
  change BN s = c • BM s
  calc
    _ = BN t := congrArg BN ht.symm
    _ = μ ηN := h₁.symm
    _ = μ (c • ηM) := congrArg μ hη
    _ = c • μ ηM := μ.map_smul c ηM
    _ = c • BM t := congrArg (fun z : Cohomology (L K (-2)) 1 => c • z) h₂
    _ = _ := congrArg (fun x : Γ(L K 2,⊤) => c • BM x) ht

end
end EPIPaperI.OriginalBinaryNormalProjectiveClassBoundary
