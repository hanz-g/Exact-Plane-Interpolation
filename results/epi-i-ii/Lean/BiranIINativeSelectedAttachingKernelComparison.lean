import BiranIINativeSelectedAttachingRestrictionKernel

/-! Rigid native k-ground restriction-kernel comparison, with actual
original module and same signed -1 shift. This isolates elaboration of
the actual Over action, not a change to the geometric assertion. -/
namespace BiranII.NativeSelectedAttachingKernelComparison
open CategoryTheory AlgebraicGeometry Scheme.Modules
open BiranII.NativeSelectedAttachingRestrictionKernel BiranII.NativeProjectiveHyperplaneIdealFrameFlexible
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualNativeRegularIdealPullback EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

def NativeAttachingRestrictionKernelComparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H D : B.IdealSheafData) (L : B.Modules) (d : ℤ) : Prop :=
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Nonempty (Γ(sameNativeWeightedDegree k b w H (d-1),⊤) ≃ₗ[k]
      LinearMap.ker (nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)))

theorem actual_native_attaching_kernel_comparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H D : B.IdealSheafData) (L : B.Modules) (d : ℤ)
    (hD : (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap (b ≫ w) = D)
    (hRegD : RegularPrincipalAroundEveryPoint D)
    (hH : HasNativeCofinalFrames H.sheaf)
    (hL : L ≅ sameNativeWeightedDegree k b w H d) :
    NativeAttachingRestrictionKernelComparison k rB b w H D L d := by
  unfold NativeAttachingRestrictionKernelComparison
  intro overB
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  exact actual_native_attaching_restriction_kernel_is_weighted_minus_one k b w
    H D hD hRegD hH d L hL
end
end BiranII.NativeSelectedAttachingKernelComparison
