import EPIPaperICriticalOriginalProperRelativeAmbientNativeH0Bijective
import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop

/-! Restrict the actual full-DVR ambient bijection to the two true kernels.
This remembers the original pulled homogeneous section. It is not a
surjectivity assertion for the quotient, nor scalar extension to all generic
sections. Evaluation of the whole kernel sheaf is a separate exact provider. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeHomogeneousNativeTopKernel
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop
open EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0Bijective
open EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection

set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ActualTopMarkedVanishing (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (D : ℕ) :=
  let π := originalRelativeTwoOpenProjection p hp
  let i := (actualWeightedOnProperRelative p hp n).subschemeι
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  {s : Γ(M, ⊤) // (((pullbackPushforwardAdjunction i).unit.app M).app ⊤).hom s = 0}

abbrev OriginalIntegralHomogeneousJetKernel (e : Base k →+* K) (p : Marks k)
    (n : Fin 10 → ℕ) (D : ℕ) :=
  {H : planeGrading (Base k) D //
    BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e H) = 0}

def original_integral_homogeneous_to_weighted_native_top_kernel
    (e : Base k →+* K) (he : Function.Injective e) (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    OriginalIntegralHomogeneousJetKernel e p n D ≃ ActualTopMarkedVanishing p hp n D := by
  let f := fun H : planeGrading (Base k) D => actual_homogeneous_native_pullAtTop p hp H
  have hf : Function.Bijective f :=
    original_proper_relative_ambient_homogeneous_bijective p hp D
  exact (Equiv.ofBijective f hf).subtypeEquiv (fun H =>
    (original_proper_homogeneous_native_closed_unit_top_zero_iff_atSites e he p hp n H).symm)

theorem original_integral_homogeneous_to_weighted_native_top_kernel_val
    (e : Base k →+* K) (he : Function.Injective e) (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ)
    (H : OriginalIntegralHomogeneousJetKernel e p n D) :
    (original_integral_homogeneous_to_weighted_native_top_kernel e he p hp n D H).val =
      actual_homogeneous_native_pullAtTop p hp H.val := rfl

end
end EPIPaperI.CriticalOriginalProperRelativeHomogeneousNativeTopKernel
