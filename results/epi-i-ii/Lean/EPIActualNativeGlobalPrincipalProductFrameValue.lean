import EPIActualNativeSiteTensorIdealMultiplication
import EPIActualNativeOpenTensorPairFrame
import EPIActualPrincipalScalarGluing

/-! When the actual product of the two regular generators equals the
same global principal equation, the pure local product frame is the
restriction of the chosen global product frame. This fixes the
comparison scalar on each actual chart before a closed pullback. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_global_principal_product_frame_value
    {X : Scheme.{u}} (I J : X.IdealSheafData) (s : Γ(X,⊤))
    (e : siteTensor I.sheaf J.sheaf ≅ (I*J).sheaf)
    (he : e.hom ≫ (I*J).sheafι =
      actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι)
    (E : O X ≅ (I*J).sheaf)
    (hE : E.hom ≫ (I*J).sheafι = (O X).globalSectionsSmul s)
    (U : X.Opens) (eI : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (eJ : O U.toScheme ≅ J.sheaf.restrict U.ι)
    (hEq : actualNativeIncludedIdealValue I U (ambientCompatibleFrameSection I.sheaf U eI) *
      actualNativeIncludedIdealValue J U (ambientCompatibleFrameSection J.sheaf U eJ) =
      X.presheaf.map U.leTop.op s) :
    e.hom.app U (ambientCompatibleFrameSection (siteTensor I.sheaf J.sheaf) U
      (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U eI eJ)) =
      E.hom.app U (1 : Γ(X,U)) := by
  let a := ambientCompatibleFrameSection I.sheaf U eI
  let b := ambientCompatibleFrameSection J.sheaf U eJ
  let T := siteTensor I.sheaf J.sheaf
  let d := ambientCompatibleFrameSection T U
    (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U eI eJ)
  have hd : d = pureSection I.sheaf J.sheaf U a b :=
    actual_native_open_tensor_pair_frame_is_pure I.sheaf J.sheaf U eI eJ
  apply (I*J).sheafι_app_injective U
  have hp : (I*J).sheafι.app U (e.hom.app U d) =
      (actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι).app U d := by
    exact congrArg (fun f : T ⟶ O X => f.app U d) he
  have hq : (I*J).sheafι.app U (E.hom.app U (1 : Γ(X,U))) =
      ((O X).globalSectionsSmul s).app U (1 : Γ(X,U)) := by
    exact congrArg (fun f : O X ⟶ O X => f.app U (1 : Γ(X,U))) hE
  have hq' : (I*J).sheafι.app U (E.hom.app U (1 : Γ(X,U))) =
      X.presheaf.map U.leTop.op s := by
    refine hq.trans ?_
    exact (native_scalar_app_eq_smul (O X) s U (1 : Γ(X,U))).trans
      (mul_one (X.presheaf.map U.leTop.op s))
  exact hp.trans ((congrArg
    ((actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι).app U).hom hd).trans
    ((actual_native_siteTensor_two_ideal_multiplication_on_pure I J U a b).trans
      (hEq.trans hq'.symm)))

end EPI.ActualSiteTensorSection
