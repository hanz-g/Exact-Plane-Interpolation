import EPIPaperINativeSignedBiprodCohomologyAxis
import EPIPaperIOriginalBinaryHomTwistedSections
import EPIPaperIOriginalBinaryQuadraticEulerSequence
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Paper I, Lemma 2.4, actual untwisted Euler LES: simultaneous annihilation under the two
specified actual signed quadratic multiplication maps is exactly the image of the native
untwisted connecting map. This is the categorical biproduct identity evaluated on real derived
cohomology, with the actual Euler row (minus Q1,Q0), not a postulated perfect pairing. -/
namespace EPIPaperI.OriginalBinaryEulerSignedAxisKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.NativeSignedBiprodCohomologyAxis
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence
  (B originalBinaryEulerLeft originalBinaryEulerRight)
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_euler_signed_axis_kernel
    (K : Type u) [Field K] (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hi : originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁ ≫ originalBinaryEulerRight K Q₀ Q₁ h₀ h₁ = 0)
    (hN : (ShortComplex.mk (originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁)
      (originalBinaryEulerRight K Q₀ Q₁ h₀ h₁) hi).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ z : Cohomology (L K (-4)) 1,
      (cohomologyMapBaseLinear K X (signedHomogeneousShift (G K) Q₀ h₀ (-4)) 1 z = 0 ∧
       cohomologyMapBaseLinear K X (signedHomogeneousShift (G K) Q₁ h₁ (-4)) 1 z = 0) ↔
        ∃ y : Cohomology (O K) 0, cohomologyδBaseLinear K X hN 0 1 rfl y = z := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  intro z
  let a : L K (-4) ⟶ L K (-2) := signedHomogeneousShift (G K) Q₀ h₀ (-4)
  let b : L K (-4) ⟶ L K (-2) := signedHomogeneousShift (G K) Q₁ h₁ (-4)
  let p : B K ⟶ O K := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
  exact actual_native_signed_biprod_les_kernel K (X := X) (A := L K (-4))
    (B := L K (-2)) (C := O K) a b p hi hN z

end
end EPIPaperI.OriginalBinaryEulerSignedAxisKernel
