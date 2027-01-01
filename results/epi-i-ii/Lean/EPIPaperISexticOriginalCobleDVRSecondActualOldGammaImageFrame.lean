import EPIPaperISexticOriginalCobleDVRSecondActualOldNormalInputs
import EPIActualNativeComparedPullbackFrameRestriction
import EPIActualNativePulledIncludedFrameAllOpens

/-! Actual old Γ ideal-module frame obtained from the true ambient
W ideal, with its literal structural inclusion. This is the old
component counterpart of the physical W seam frame, on the same
original total and old schemes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualHorizontalPullbackFrame
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev I := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev N := (pullback (j K v)).obj (I K v).sheaf
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem old_gamma_native_pullback_same_inclusion :
    ∃ e : N K v ≅ (D K).sheaf,
      e.hom≫(D K).sheafι=nativePulledIncludedIdeal (j K v) (I K v) :=
  exists_native_pullback_regular_ideal_iso_of_atlases (j K v) (I K v) (D K)
    (original_Coble_actual_old_normal_W_comap K v)
    (original_Coble_actual_old_normal_W_regular K v)
    (originalCobleOldStrictTransform_regular_principal_everywhere K)

def originalActualOldGammaIdealPullbackIso : N K v ≅ (D K).sheaf :=
  Classical.choose (old_gamma_native_pullback_same_inclusion K v)

theorem original_actual_old_Gamma_ideal_pullback_iso_insertion :
    (originalActualOldGammaIdealPullbackIso K v).hom≫(D K).sheafι =
      nativePulledIncludedIdeal (j K v) (I K v) :=
  Classical.choose_spec (old_gamma_native_pullback_same_inclusion K v)

def originalActualOldGammaImageFrame (U : (Y K v).Opens)
    (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι) :
    O ((j K v)⁻¹ᵁ U).toScheme ≅ (D K).sheaf.restrict ((j K v)⁻¹ᵁ U).ι :=
  comparedPullbackFrame (j K v) U (I K v).sheaf (D K).sheaf
    (originalActualOldGammaIdealPullbackIso K v).symm a

theorem original_actual_old_Gamma_image_frame_inclusion (U : (Y K v).Opens)
    (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι) :
    (D K).sheafι.app ((j K v)⁻¹ᵁ U)
      (ambientCompatibleFrameSection (D K).sheaf ((j K v)⁻¹ᵁ U)
        (originalActualOldGammaImageFrame K v U a)) =
      (j K v).app U ((I K v).sheafι.app U (ambientCompatibleFrameSection (I K v).sheaf U a)) := by
  let V := (j K v)⁻¹ᵁ U
  let E := originalActualOldGammaIdealPullbackIso K v
  let F := pullbackOpenFrame (j K v) U (I K v).sheaf a
  let s := ambientCompatibleFrameSection (N K v) V F
  have hC : ambientCompatibleFrameSection (D K).sheaf V (originalActualOldGammaImageFrame K v U a) =
      E.hom.app V s :=
    (compared_pullback_frame_ambient_native_section (j K v) U (I K v).sheaf
      (D K).sheaf E.symm a).trans
      (congrArg (E.hom.app V).hom
        (actual_pullback_open_frame_ambient_section (j K v) U (I K v).sheaf a).symm)
  exact (congrArg ((D K).sheafι.app V).hom hC).trans
    ((congrArg (fun m : N K v ⟶ O (S K) => m.app V s)
      (original_actual_old_Gamma_ideal_pullback_iso_insertion K v)).trans
      (actual_native_pulled_included_ideal_value_of_frame (j K v) (I K v) U a))

end EPIPaperISexticProj.E0AlgebraicSpecialization
