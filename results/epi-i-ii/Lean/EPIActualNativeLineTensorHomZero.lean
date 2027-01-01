import EPIActualNativeLinearHomGlobalSections
import EPIActualNativeLineHomCancellationGlobal

/-! If actual native Hom(A,B) vanishes, tensoring the same cofinally framed native line on both
factors retains that actual vanishing. The proof uses the native sheaf Hom comparison, not an
abstract equality of dimensions. -/
noncomputable section
namespace EPI.ActualNativeLineHomCancellation
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_Hom_tensor_common_line_zero
    {X : Scheme.{u}} (A B L : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B) (hL : HasNativeCofinalFrames L)
    (hzero : ∀ m : A ⟶ B, m = 0) (m : siteTensor A L ⟶ siteTensor B L) : m = 0 := by
  obtain ⟨e⟩ := actual_native_Hom_tensor_cancellation_of_cofinal_frames A B L hA hB hL
  let F := nativeGlobalLinearHomSectionsEquiv (siteTensor A L) (siteTensor B L)
  let G := nativeGlobalLinearHomSectionsEquiv A B
  apply F.injective
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
  apply G.symm.injective
  exact (hzero _).trans (hzero _).symm

end EPI.ActualNativeLineHomCancellation
