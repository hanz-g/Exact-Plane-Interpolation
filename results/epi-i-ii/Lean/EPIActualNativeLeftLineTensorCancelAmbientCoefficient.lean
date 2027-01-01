import EPIActualSiteTensorCommPureFrame
import EPIActualNativeLineTensorCancelAmbientCoefficient
import EPIActualNativeAmbientHomFrameValue

/-! Cancel the actual left common line, preserving the literal ambient
frame coefficients. The canonical Tau symmetry sends the same native
pair frame, so cancellation does not choose an unrelated scale. -/
noncomputable section
namespace EPI.ActualNativeLeftLineTensorCancellation
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLineHomCancellation
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_siteTensor_left_common_line_cancel_ambient_coefficients
    {X : Scheme.{u}} (D A B : X.Modules)
    (hD : HasNativeCofinalFrames D) (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    (z : siteTensor D A ≅ siteTensor D B) :
    ∃ e : A ≅ B, ∀ (U : X.Opens)
      (c : O U.toScheme ≅ D.restrict U.ι)
      (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι),
      ambientNativeHomFrameCoefficient e.hom U a b =
        ambientNativeHomFrameCoefficient z.hom U
          (actualNativeOpenTensorPairFrame D A U c a)
          (actualNativeOpenTensorPairFrame D B U c b) := by
  let α : siteTensor A D ≅ siteTensor D A := TauCeti.SheafOfModules.tensorProductComm X.sheaf A D
  let β : siteTensor D B ≅ siteTensor B D := TauCeti.SheafOfModules.tensorProductComm X.sheaf D B
  let k := α ≪≫ z ≪≫ β
  obtain ⟨e,he⟩ := actual_native_siteTensor_common_line_cancel_ambient_coefficients A B D hA hB hD k
  refine ⟨e,?_⟩
  intro U c a b
  refine (he U a b c).trans ?_
  let a1 := actualNativeOpenTensorPairFrame A D U a c
  let b1 := actualNativeOpenTensorPairFrame B D U b c
  let a0 := actualNativeOpenTensorPairFrame D A U c a
  let b0 := actualNativeOpenTensorPairFrame D B U c b
  let s := ambientCompatibleFrameSection (siteTensor B D) U b1
  let r := ambientNativeHomFrameCoefficient z.hom U a0 b0
  have hα := actual_native_open_tensor_pair_frame_comm A D U a c
  have hβ := actual_native_open_tensor_pair_frame_comm D B U c b
  have hz := actual_native_ambient_Hom_frame_value z.hom U a0 b0
  have hk : k.hom.app U (ambientCompatibleFrameSection (siteTensor A D) U a1) = r • s := by
    change β.hom.app U (z.hom.app U (α.hom.app U
      (ambientCompatibleFrameSection (siteTensor A D) U a1))) = r • s
    rw [hα,hz]
    exact (Scheme.Modules.Hom.app_smul β.hom r
      (ambientCompatibleFrameSection (siteTensor D B) U b0)).trans (congrArg (r • ·) hβ)
  have hkc := actual_native_ambient_Hom_frame_value k.hom U a1 b1
  have hId : (siteTensor B D).presheaf.map (homOfLE (le_rfl : U≤U)).op s = s := by
    rw [show (homOfLE (le_rfl : U≤U) : U⟶U) = 𝟙 U from Subsingleton.elim _ _,op_id]
    exact ConcreteCategory.congr_hom ((siteTensor B D).presheaf.map_id (op U)) s
  apply (ambientCompatibleFrameSection_bijective (siteTensor B D) U b1 U le_rfl).injective
  change ambientNativeHomFrameCoefficient k.hom U a1 b1 •
      (siteTensor B D).presheaf.map (homOfLE (le_rfl : U≤U)).op s =
    r • (siteTensor B D).presheaf.map (homOfLE (le_rfl : U≤U)).op s
  rw [hId]
  exact hkc.symm.trans hk
end EPI.ActualNativeLeftLineTensorCancellation
