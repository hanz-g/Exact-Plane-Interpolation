import BiranIINativeAttachingBinaryQuotientLift
import BiranIINativeWeightedSelectedDerivedImage

/-! Genuine Ext-derived H¹ vanishing of the actual nonnegative binary
attaching twist, using the proven actual quotient-section lift.
The generic H¹-flasque-resolution provider is independent of dimension. -/
namespace BiranII.NativeAttachingBinaryHOneZero
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveForms
open BiranII.NativeAttachingBinaryQuotientLift BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.NativeIsoUniversalQuotientLift BiranII.NativeWeightedSelectedDerivedImage
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_attaching_binary_HOne_zero (k : Type u) [Field k] (n : ℕ) :
    let P := Proj (attachingGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
    Subsingleton (Cohomology (Proj.twistingSheaf (attachingGrading k) (n:ℤ)) 1) := by
  intro P overP
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : IsIntegral P := actual_native_coordinate_projective_space_integral (k := k) firstAttachingLabel
  let O := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
  have hO : HasNativeCofinalFrames O :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : AttachingLabels → MvPolynomial AttachingLabels k)
      (baseCoord_degree k) (actual_attaching_coordinate_opens_cover k) (n:ℤ)
  have hLift : NativeUniversalQuotientLift O := by
    intro M N f g hfg hC
    exact actual_native_attaching_binary_quotient_lift k n M N f g hfg hC
  exact actual_native_plane_quotient_lift_HOne_zero k O hO hLift

end
end BiranII.NativeAttachingBinaryHOneZero
