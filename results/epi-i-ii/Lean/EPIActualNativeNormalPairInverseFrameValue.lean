import EPIActualNativeOpenTensorPairFrame
import EPIActualNativeAmbientHomFrameValue

noncomputable section
namespace EPI.ActualNativeNormalPairInverseFrame
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable {X : Scheme.{u}} (D A B : X.Modules) (U : X.Opens)
variable (c c' : O U.toScheme ≅ D.restrict U.ι)
variable (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
variable (eA : O X ≅ siteTensor D A) (eB : O X ≅ siteTensor D B) (lam : (Γ(X,U))ˣ)

theorem actual_native_normal_pair_inverse_frame_value
    (hLam : ambientCompatibleFrameSection D U c' =
      (↑lam : Γ(X,U)) • ambientCompatibleFrameSection D U c)
    (hA : eA.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c' a))
    (hB : eB.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D B) U (actualNativeOpenTensorPairFrame D B U c b)) :
    (eA.symm ≪≫ eB).hom.app U
      (ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c a)) =
    (↑lam⁻¹ : Γ(X,U)) •
      ambientCompatibleFrameSection (siteTensor D B) U (actualNativeOpenTensorPairFrame D B U c b) := by
  let z := eA.symm ≪≫ eB
  let dc := ambientCompatibleFrameSection D U c
  let ac := ambientCompatibleFrameSection A U a
  let sA := ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c a)
  let sB := ambientCompatibleFrameSection (siteTensor D B) U (actualNativeOpenTensorPairFrame D B U c b)
  have hP := pureSection_smul_smul D A U (↑lam : Γ(X,U)) 1 dc ac
  rw [one_smul,mul_one] at hP
  have ha : eA.hom.app U (1 : Γ(X,U)) = (↑lam : Γ(X,U)) • sA := by
    calc
      _ = pureSection D A U (ambientCompatibleFrameSection D U c') ac :=
        hA.trans (actual_native_open_tensor_pair_frame_is_pure D A U c' a)
      _ = pureSection D A U ((↑lam : Γ(X,U)) • dc) ac :=
        congrArg (fun s => pureSection D A U s ac) hLam
      _ = (↑lam : Γ(X,U)) • pureSection D A U dc ac := hP
      _ = _ := congrArg ((↑lam : Γ(X,U)) • ·)
        (actual_native_open_tensor_pair_frame_is_pure D A U c a).symm
  have hz : z.hom.app U (eA.hom.app U (1 : Γ(X,U))) = eB.hom.app U (1 : Γ(X,U)) := by
    change eB.hom.app U (eA.inv.app U (eA.hom.app U (1 : Γ(X,U)))) = _
    exact congrArg (eB.hom.app U).hom
      (congrArg (fun k : O X ⟶ O X => k.app U (1 : Γ(X,U))) eA.hom_inv_id)
  rw [ha,hB] at hz
  have hv : (↑lam : Γ(X,U)) • z.hom.app U sA = sB :=
    (Scheme.Modules.Hom.app_smul z.hom (↑lam : Γ(X,U)) sA).symm.trans hz
  change z.hom.app U sA = (↑lam⁻¹ : Γ(X,U)) • sB
  calc
    _ = (↑lam⁻¹ : Γ(X,U)) • ((↑lam : Γ(X,U)) • z.hom.app U sA) := by
      rw [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
    _ = _ := congrArg ((↑lam⁻¹ : Γ(X,U)) • ·) hv

theorem actual_native_normal_pair_inverse_ambient_coefficient
    (hLam : ambientCompatibleFrameSection D U c' =
      (↑lam : Γ(X,U)) • ambientCompatibleFrameSection D U c)
    (hA : eA.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D A) U (actualNativeOpenTensorPairFrame D A U c' a))
    (hB : eB.hom.app U (1 : Γ(X,U)) =
      ambientCompatibleFrameSection (siteTensor D B) U (actualNativeOpenTensorPairFrame D B U c b)) :
    ambientNativeHomFrameCoefficient (eA.symm ≪≫ eB).hom U
      (actualNativeOpenTensorPairFrame D A U c a) (actualNativeOpenTensorPairFrame D B U c b) =
      (↑lam⁻¹ : Γ(X,U)) := by
  let z := eA.symm ≪≫ eB
  let aT := actualNativeOpenTensorPairFrame D A U c a
  let bT := actualNativeOpenTensorPairFrame D B U c b
  let sB := ambientCompatibleFrameSection (siteTensor D B) U bT
  have hValue := actual_native_ambient_Hom_frame_value z.hom U aT bT
  have hInv := actual_native_normal_pair_inverse_frame_value D A B U c c' a b eA eB lam hLam hA hB
  have hId : (siteTensor D B).presheaf.map (homOfLE (le_rfl : U≤U)).op sB = sB := by
    rw [show (homOfLE (le_rfl : U≤U) : U⟶U) = 𝟙 U from Subsingleton.elim _ _,op_id]
    exact ConcreteCategory.congr_hom ((siteTensor D B).presheaf.map_id (op U)) sB
  apply (ambientCompatibleFrameSection_bijective (siteTensor D B) U bT U le_rfl).injective
  change ambientNativeHomFrameCoefficient z.hom U aT bT •
      (siteTensor D B).presheaf.map (homOfLE (le_rfl : U≤U)).op sB =
    (↑lam⁻¹ : Γ(X,U)) • (siteTensor D B).presheaf.map (homOfLE (le_rfl : U≤U)).op sB
  rw [hId]
  exact hValue.symm.trans hInv

end EPI.ActualNativeNormalPairInverseFrame
