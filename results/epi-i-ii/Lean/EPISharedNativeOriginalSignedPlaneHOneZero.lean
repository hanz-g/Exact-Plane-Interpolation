import BiranIIOriginalPlaneNativeGlobalQuotientLift
import BiranIINativeWeightedSelectedDerivedImage

/-! Actual signed-degree H¹ vanishing on the ORIGINAL three-coordinate
projective plane. Use its already checked native quotient-section
lifting theorem for every integer twist, and the genuine Ext-derived
H¹ vanishing comparison. No positive-degree assumption. -/
namespace EPIShared.NativeOriginalSignedPlaneHOneZero
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.OriginalPlaneNativeGlobalQuotientLift
open BiranII.NativeStandardProjectivePlaneIntegral BiranII.NativeIsoUniversalQuotientLift
open BiranII.NativeWeightedSelectedDerivedImage
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_signed_plane_HOne_zero (k : Type u) [Field k] (D : ℤ) :
    Subsingleton (Cohomology (Proj.twistingSheaf (planeGrading k) D) 1) := by
  let P := Proj (planeGrading k)
  let _ : P.Over (Spec (CommRingCat.of k)) :=
    ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
  let _ : IsIntegral P := actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let O := Proj.twistingSheaf (planeGrading k) D
  have hCov : (⨆ i : Fin 3, Proj.basicOpen (planeGrading k) (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (planeGrading k) MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hO : HasNativeCofinalFrames O :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov D
  have hLift : NativeUniversalQuotientLift O := by
    intro M N f g hfg hC
    exact actual_original_plane_native_global_quotient_lift k D M N f g hfg hC
  exact actual_native_plane_quotient_lift_HOne_zero k O hO hLift

end
end EPIShared.NativeOriginalSignedPlaneHOneZero
