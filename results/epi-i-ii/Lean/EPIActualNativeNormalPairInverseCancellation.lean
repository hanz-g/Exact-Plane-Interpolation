import EPIActualNativeLeftLineTensorCancelAmbientCoefficient
import EPIActualNativeNormalPairInverseFrameValue

/-! Cancelling the actual common ideal factor of the two genuine
normal-product pairings retains the inverse of the included ideal
frame's scalar. One and the same global iso works on every open. -/
noncomputable section
namespace EPI.ActualNativeNormalPairInverseCancellation
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualNativeLeftLineTensorCancellation EPI.ActualNativeNormalPairInverseFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def NativeNormalPairInverseCoefficientProperty {X : Scheme.{u}} (D A B : X.Modules)
    (eA : O X ≅ siteTensor D A) (eB : O X ≅ siteTensor D B) (e : A ≅ B) : Prop :=
  ∀ (U : X.Opens) (c c' : O U.toScheme ≅ D.restrict U.ι)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (ell : (Γ(X,U))ˣ),
    ambientCompatibleFrameSection D U c' = (↑ell : Γ(X,U)) • ambientCompatibleFrameSection D U c →
    eA.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c' a) →
    eB.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D B) U (actualNativeOpenTensorPairFrame D B U c b) →
    ambientNativeHomFrameCoefficient e.hom U a b = (↑ell⁻¹ : Γ(X,U))

theorem actual_native_normal_pair_inverse_cancellation
    {X : Scheme.{u}} (D A B : X.Modules)
    (hD : HasNativeCofinalFrames D) (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    (eA : O X ≅ siteTensor D A) (eB : O X ≅ siteTensor D B) :
    ∃ e : A ≅ B, NativeNormalPairInverseCoefficientProperty D A B eA eB e := by
  obtain ⟨e,he⟩ := actual_native_siteTensor_left_common_line_cancel_ambient_coefficients D A B
    hD hA hB (eA.symm ≪≫ eB)
  refine ⟨e,?_⟩
  intro U c c' a b ell hEll hA' hB'
  exact (he U c a b).trans
    (actual_native_normal_pair_inverse_ambient_coefficient D A B U c c' a b eA eB ell hEll hA' hB')
end EPI.ActualNativeNormalPairInverseCancellation
