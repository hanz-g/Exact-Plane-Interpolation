import EPIActualNativeGlobalPrincipalProductFrameValue

/-! A scaled generator of a true product ideal module inside any
larger ideal is determined by its literal function under the common
inclusion. Useful for the actual cubic F/C² frame. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_product_frame_into_larger_ideal_of_scaled_insertion
    {X : Scheme.{u}} (I J D : X.IdealSheafData) (hID : I*J ≤ D)
    (e : siteTensor I.sheaf J.sheaf ≅ (I*J).sheaf)
    (he : e.hom ≫ (I*J).sheafι =
      actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι)
    (U : X.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
    (s : Γ(D.sheaf,U)) (w : (Γ(X,U))ˣ)
    (hs : (↑w : Γ(X,U)) * actualNativeIncludedIdealValue D U s =
      actualNativeIncludedIdealValue I U (ambientCompatibleFrameSection I.sheaf U a) *
      actualNativeIncludedIdealValue J U (ambientCompatibleFrameSection J.sheaf U b)) :
    s = (↑w⁻¹ : Γ(X,U)) •
      ((e.hom ≫ (I*J).sheafHomOfLE hID).app U
        (ambientCompatibleFrameSection (siteTensor I.sheaf J.sheaf) U
          (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b))) := by
  let T := siteTensor I.sheaf J.sheaf
  let c := ambientCompatibleFrameSection T U (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b)
  let f : T ⟶ D.sheaf := e.hom ≫ (I*J).sheafHomOfLE hID
  have hF : f ≫ D.sheafι = actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι := by
    let j : (I*J).sheaf ⟶ D.sheaf := (I*J).sheafHomOfLE hID
    have hι : j ≫ D.sheafι = (I*J).sheafι := (I*J).sheafHomOfLE_sheafι hID
    exact (Category.assoc e.hom j D.sheafι).trans
      ((congrArg (e.hom ≫ ·) hι).trans he)
  have hVal : actualNativeIncludedIdealValue D U (f.app U c) =
      actualNativeIncludedIdealValue I U (ambientCompatibleFrameSection I.sheaf U a) *
        actualNativeIncludedIdealValue J U (ambientCompatibleFrameSection J.sheaf U b) := by
    refine (congrArg (fun z : T ⟶ O X => z.app U c) hF).trans ?_
    have hc : c = pureSection I.sheaf J.sheaf U
      (ambientCompatibleFrameSection I.sheaf U a) (ambientCompatibleFrameSection J.sheaf U b) :=
      actual_native_open_tensor_pair_frame_is_pure I.sheaf J.sheaf U a b
    exact (congrArg ((actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι).app U).hom hc).trans
      (actual_native_siteTensor_two_ideal_multiplication_on_pure I J U _ _)
  apply D.sheafι_app_injective U
  change actualNativeIncludedIdealValue D U s =
    D.sheafι.app U ((↑w⁻¹ : Γ(X,U)) • f.app U c)
  rw [D.sheafι.app_smul]
  change actualNativeIncludedIdealValue D U s =
    (↑w⁻¹ : Γ(X,U)) * actualNativeIncludedIdealValue D U (f.app U c)
  rw [hVal,← hs,← mul_assoc,w.inv_mul,one_mul]

end EPI.ActualSiteTensorSection
