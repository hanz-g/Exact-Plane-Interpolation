import EPIActualSiteTensorCommPureFrame
import EPIActualNativeTrivializationFrameCoefficient

/-! Ordinary native tensor commutation and comparison of two genuine global
unit frames. All physical modules are abstracted so an actual geometric
base change is not unfolded in the frame coefficient calculation. -/
noncomputable section
namespace EPI.ActualNativeAmbientHomCoefficientOverlap
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_coefficient_of_swapped_trivialization_comparison
    {X : Scheme.{u}} (N J L : X.Modules)
    (eτ : O X ≅ siteTensor L N) (eC : O X ≅ siteTensor J L)
    (U : X.Opens)
    (a : O U.toScheme ≅ N.restrict U.ι)
    (b : O U.toScheme ≅ J.restrict U.ι)
    (c : O U.toScheme ≅ L.restrict U.ι) (r : Γ(X,U))
    (hτ : eτ.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor L N) U
        (actualNativeOpenTensorPairFrame L N U c a))
    (hC : eC.hom.app U (1 : Γ(X,U)) =
      r • ambientCompatibleFrameSection (siteTensor J L) U
        (actualNativeOpenTensorPairFrame J L U b c)) :
    ambientNativeHomFrameCoefficient
      (TauCeti.SheafOfModules.tensorProductComm X.sheaf N L ≪≫ eτ.symm ≪≫ eC).hom U
      (actualNativeOpenTensorPairFrame N L U a c)
      (actualNativeOpenTensorPairFrame J L U b c) = r := by
  let σ : siteTensor N L ≅ siteTensor L N := TauCeti.SheafOfModules.tensorProductComm X.sheaf N L
  let s := ambientCompatibleFrameSection (siteTensor N L) U
    (actualNativeOpenTensorPairFrame N L U a c)
  let t := ambientCompatibleFrameSection (siteTensor L N) U
    (actualNativeOpenTensorPairFrame L N U c a)
  have hs : σ.hom.app U s = t := actual_native_open_tensor_pair_frame_comm N L U a c
  have hInv : eτ.inv.app U t = (1 : Γ(X,U)) :=
    (congrArg (eτ.inv.app U).hom hτ).symm.trans
      (congrArg (fun q : O X ⟶ O X => q.app U (1 : Γ(X,U))) eτ.hom_inv_id)
  apply actual_native_ambient_coefficient_of_frame_value
  change eC.hom.app U (eτ.inv.app U (σ.hom.app U s)) =
    r • ambientCompatibleFrameSection (siteTensor J L) U (actualNativeOpenTensorPairFrame J L U b c)
  rw [hs,hInv]
  exact hC

end EPI.ActualNativeAmbientHomCoefficientOverlap
