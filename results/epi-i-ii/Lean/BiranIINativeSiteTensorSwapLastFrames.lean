import EPIActualNativeOpenTensorPairFrame
import EPISchemeNativeCoverFrameCocycleIso

namespace BiranII.NativeSiteTensorSwapLastFrames
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

variable {X : Scheme.{u}} (A B C : X.Modules)
variable {U : X.Opens} (e : O U.toScheme ≅ A.restrict U.ι)
  (f : O U.toScheme ≅ B.restrict U.ι) (g : O U.toScheme ≅ C.restrict U.ι)

def startFrame : O U.toScheme ≅ (siteTensor (siteTensor A B) C).restrict U.ι :=
  actualNativeOpenTensorPairFrame (siteTensor A B) C U (actualNativeOpenTensorPairFrame A B U e f) g

def swapFrame : O U.toScheme ≅ (siteTensor (siteTensor A C) B).restrict U.ι :=
  actualNativeOpenTensorPairFrame (siteTensor A C) B U (actualNativeOpenTensorPairFrame A C U e g) f

theorem actual_start_frame_value :
    ambientCompatibleFrameSection (siteTensor (siteTensor A B) C) U (startFrame A B C e f g) =
      pureSection (siteTensor A B) C U
        (pureSection A B U (ambientCompatibleFrameSection A U e) (ambientCompatibleFrameSection B U f))
        (ambientCompatibleFrameSection C U g) :=
  (actual_native_open_tensor_pair_frame_is_pure (siteTensor A B) C U
    (actualNativeOpenTensorPairFrame A B U e f) g).trans
    (congrArg (fun z => pureSection (siteTensor A B) C U z (ambientCompatibleFrameSection C U g))
      (actual_native_open_tensor_pair_frame_is_pure A B U e f))

theorem actual_swap_frame_value :
    ambientCompatibleFrameSection (siteTensor (siteTensor A C) B) U (swapFrame A B C e f g) =
      pureSection (siteTensor A C) B U
        (pureSection A C U (ambientCompatibleFrameSection A U e) (ambientCompatibleFrameSection C U g))
        (ambientCompatibleFrameSection B U f) :=
  actual_start_frame_value A C B e g f

theorem actual_restricted_start_frame_value {V : X.Opens} (h : V ≤ U) :
    (siteTensor (siteTensor A B) C).presheaf.map (homOfLE h).op
      (ambientCompatibleFrameSection (siteTensor (siteTensor A B) C) U (startFrame A B C e f g)) =
    pureSection (siteTensor A B) C V
      (pureSection A B V (A.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection A U e))
        (B.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection B U f)))
      (C.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection C U g)) := by
  rw [actual_start_frame_value,pureSection_restrict,pureSection_restrict]

theorem actual_restricted_swap_frame_value {V : X.Opens} (h : V ≤ U) :
    (siteTensor (siteTensor A C) B).presheaf.map (homOfLE h).op
      (ambientCompatibleFrameSection (siteTensor (siteTensor A C) B) U (swapFrame A B C e f g)) =
    pureSection (siteTensor A C) B V
      (pureSection A C V (A.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection A U e))
        (C.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection C U g)))
      (B.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection B U f)) :=
  actual_restricted_start_frame_value A C B e g f h
end
end BiranII.NativeSiteTensorSwapLastFrames
