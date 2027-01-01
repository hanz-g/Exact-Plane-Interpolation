import EPIPaperICriticalOriginalProperRelativeAmbientNativeH0Bijective
import EPIPaperICriticalOriginalProjectiveNativeHomogeneousPullbackScalar

/-! Ambient pullback of homogeneous forms to the actual proper full-DVR
family as a linear equivalence for its native structural scalar action. -/
namespace EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0DVRLinear
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
open EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0Bijective

def actualAmbientNativeDVRLinearEquiv (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ) :
    let π := originalRelativeTwoOpenProjection p hp
    let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
    letI : Module (Base k) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (originalNativeProjectiveTopCoefficient π)
    planeGrading (Base k) D ≃ₗ[Base k] Γ(M, ⊤) := by
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  letI : Module (Base k) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (originalNativeProjectiveTopCoefficient π)
  change planeGrading (Base k) D ≃ₗ[Base k] Γ(M, ⊤)
  let L := Twist (Base k) (D : ℤ)
  let η := (pullbackPushforwardAdjunction π).unit.app L
  let r : (⊤ : (originalRelativeTwoOpenGlued p hp).Opens) ⟶ π ⁻¹ᵁ ⊤ :=
    homOfLE (Scheme.Hom.preimage_top π).ge
  let a : planeGrading (Base k) D →+ Γ(M, ⊤) :=
    ((M.presheaf.map r.op).hom).comp
      (((η.app ⊤).hom).comp (Proj.toTwistingSheaf (planeGrading (Base k)) (rfl : (D : ℤ) = D) ⊤))
  have ha : Function.Bijective a :=
    original_proper_relative_ambient_homogeneous_bijective p hp D
  exact
    { toEquiv := Equiv.ofBijective a ha
      map_add' := map_add a
      map_smul' := fun c F => original_native_projective_pull_homogeneous_smul π c F }

theorem actualAmbientNativeDVRLinearEquiv_apply (p : Marks k)
    (hp : Function.Injective (centralMarks p)) {D : ℕ} (F : planeGrading (Base k) D) :
    actualAmbientNativeDVRLinearEquiv p hp D F =
      originalNativeProjectivePullHomogeneous (originalRelativeTwoOpenProjection p hp) F := rfl

end
end EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0DVRLinear
