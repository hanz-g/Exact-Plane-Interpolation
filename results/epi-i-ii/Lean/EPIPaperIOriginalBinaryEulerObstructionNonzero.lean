import EPIPaperIOriginalBinaryEulerTwistedBoundary
import EPIPaperIOriginalBinaryNormalQuadraticBoundarySigned
import EPIPaperIOriginalBinaryPolynomialTwistingGlobalSurjectivity

/-! Paper I Lemma 2.4: every actual homogeneous basepoint-free ordered
quadratic Euler row has nonzero untwisted unit obstruction class,
not just the explicit axis pencil. The actual twisted boundary is
nonzero, every native quadratic section is homogeneous, and the
actual signed LES naturality sends zero obstruction to zero boundary.
This supplies the nonzero direction to select using the native
surjective twenty-coordinate velocity map. -/
namespace EPIPaperI.OriginalBinaryEulerObstructionNonzero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight original_binary_quadratic_euler_shortExact)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open EPIPaperI.OriginalBinaryNormalQuadraticBoundarySigned
open EPIPaperI.OriginalBinaryEulerTwistedBoundary
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection actualTwistedQuotient)
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryPolynomialTwisting
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_quadratic_euler_obstruction_nonzero
    (K : Type u) [Field K] (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    let i := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
    let p := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
    ∃ (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact),
      originalBinaryNormalObstructionClass K i p hi hN ≠ 0 := by
  intro X overX i p
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  obtain ⟨hi,hN⟩ := original_binary_quadratic_euler_shortExact K Q₀ Q₁ h₀ h₁ hCover
  obtain ⟨hz,hS,_hSur,hNZ⟩ := original_binary_euler_twisted_boundary_surjective K Q₀ Q₁ h₀ h₁ hCover
  refine ⟨hi,hN,?_⟩
  intro hη
  apply hNZ
  apply LinearMap.ext
  intro z
  obtain ⟨F,hF⟩ := original_binary_quadratic_global_surjective K z
  have hRead : qSection K F.val F.property = z := hF
  change originalBinaryNormalBoundary K i p hz hS z = 0
  exact (congrArg (originalBinaryNormalBoundary K i p hz hS) hRead).symm.trans
    ((original_binary_normal_quadratic_boundary_signed K i p hi hN hz hS F.val F.property).symm.trans
      ((congrArg (cohomologyMapBaseLinear K X
        (signedHomogeneousShift (G K) F.val F.property (-4)) 1) hη).trans (map_zero _)))

end
end EPIPaperI.OriginalBinaryEulerObstructionNonzero
