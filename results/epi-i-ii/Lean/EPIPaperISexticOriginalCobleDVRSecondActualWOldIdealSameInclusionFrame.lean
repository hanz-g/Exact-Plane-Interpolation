import EPIPaperISexticOriginalCobleDVRSecondActualWNormalAllFrames
import EPIActualNativeComparedPullbackFrameRestriction

/-! Actual W physical Γ-seam frame from the actual old ambient
ideal frame. The native image comparison preserves the literal
inclusion, so its physical D frame automatically has precisely
the scalar required by the true τ all-frame normal product. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualHorizontalPullbackFrame
open EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev j := originalCobleDVRSecondGlobalWToSecond K v
private abbrev I := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D := (originalCobleDVRSecondCentralGammaToW K v).ker
private abbrev N := (pullback (j K v)).obj (I K v).sheaf
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_actual_W_old_ideal_pullback_same_inclusion :
    ∃ e : N K v ≅ (D K v).sheaf,
      e.hom≫(D K v).sheafι=nativePulledIncludedIdeal (j K v) (I K v) :=
  exists_native_pullback_regular_ideal_iso_of_atlases (j K v) (I K v) (D K v)
    (original_coble_actual_old_ambient_ideal_on_global_W K v)
    (original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v)
    (original_coble_actual_W_seam_ideal_regular_principal_everywhere K v)

def originalActualWOldIdealPullbackIso : N K v ≅ (D K v).sheaf :=
  Classical.choose (original_actual_W_old_ideal_pullback_same_inclusion K v)

theorem original_actual_W_old_ideal_pullback_iso_insertion :
    (originalActualWOldIdealPullbackIso K v).hom≫(D K v).sheafι=
      nativePulledIncludedIdeal (j K v) (I K v) :=
  Classical.choose_spec (original_actual_W_old_ideal_pullback_same_inclusion K v)

def originalActualWOldIdealImageFrame (U : (Y K v).Opens)
    (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι) :
    O ((j K v)⁻¹ᵁ U).toScheme ≅ (D K v).sheaf.restrict ((j K v)⁻¹ᵁ U).ι :=
  comparedPullbackFrame (j K v) U (I K v).sheaf (D K v).sheaf
    (originalActualWOldIdealPullbackIso K v).symm a

theorem original_actual_W_old_ideal_image_frame_inclusion (U : (Y K v).Opens)
    (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι) :
    (D K v).sheafι.app ((j K v)⁻¹ᵁ U)
      (ambientCompatibleFrameSection (D K v).sheaf ((j K v)⁻¹ᵁ U)
        (originalActualWOldIdealImageFrame K v U a)) =
      (j K v).app U ((I K v).sheafι.app U (ambientCompatibleFrameSection (I K v).sheaf U a)) := by
  let V := (j K v)⁻¹ᵁ U
  let E := originalActualWOldIdealPullbackIso K v
  let F := pullbackOpenFrame (j K v) U (I K v).sheaf a
  let s := ambientCompatibleFrameSection (N K v) V F
  have hC : ambientCompatibleFrameSection (D K v).sheaf V (originalActualWOldIdealImageFrame K v U a)=
      E.hom.app V s :=
    (compared_pullback_frame_ambient_native_section (j K v) U (I K v).sheaf
      (D K v).sheaf E.symm a).trans
      (congrArg (E.hom.app V).hom
        (actual_pullback_open_frame_ambient_section (j K v) U (I K v).sheaf a).symm)
  exact (congrArg ((D K v).sheafι.app V).hom hC).trans
    ((congrArg (fun m : N K v ⟶ O (W K v) => m.app V s)
      (original_actual_W_old_ideal_pullback_iso_insertion K v)).trans
      (actual_native_pulled_included_ideal_value_of_frame (j K v) (I K v) U a))

end EPIPaperISexticProj.E0AlgebraicSpecialization
