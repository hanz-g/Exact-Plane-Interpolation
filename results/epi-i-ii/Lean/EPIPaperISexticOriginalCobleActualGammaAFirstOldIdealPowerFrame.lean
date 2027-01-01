import EPIPaperISexticOriginalCobleDVRActualGammaAOldResidualSameFrame
import EPIActualNativeIdealPowerGeneratorFrame
import EPIActualNativePulledIncludedFrameAllOpens

/-! Exact physical J^t source frame on the chosen Γ_A first-family
open, with its literal reduced radius^t frame on the original old
affine. The very same old same-inclusion iso in the W horizontal
source comparison carries these frames (no independent unit). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativePulledFrameUnit
open EPI.ActualNativeRegularIdealPullback EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev j := originalCobleDVROldToFirst K (v K)
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev u₀ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A) (u K A)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleActualGammaAFirstIdealPowerPhysicalFrame
    (A : D K) (hu : IsRegular (u K A)) (t : ℕ) :
    O (U K A).val.toScheme ≅ ((J K)^t).sheaf.restrict (U K A).val.ι :=
  actualNativeIdealPowerGeneratorFrame (J K) (U K A) (u K A) hu
    (originalCobleDVRActualGammaAFrameRadius_generates K A) t

def originalCobleActualGammaAOldIdealPowerPhysicalFrame (A : D K) (t : ℕ) :
    O (U₀ K A).val.toScheme ≅ ((J₀ K)^t).sheaf.restrict (U₀ K A).val.ι :=
  actualNativeIdealPowerGeneratorFrame (J₀ K) (U₀ K A) (u₀ K A)
    (originalCobleDVRActualGammaAFrameRadius_old_regular K A)
    (original_coble_actual_GammaA_corrected_old_J_generator K A) t

theorem original_coble_actual_GammaA_first_old_ideal_power_frame_value
    (A : D K) (hu : IsRegular (u K A)) (t : ℕ)
    (e : (pullback (j K)).obj ((J K)^t).sheaf ≅ ((J₀ K)^t).sheaf)
    (he : e.hom ≫ ((J₀ K)^t).sheafι = nativePulledIncludedIdeal (j K) ((J K)^t)) :
    e.hom.app (U₀ K A).val
      (ambientCompatibleFrameSection ((pullback (j K)).obj ((J K)^t).sheaf) (U₀ K A).val
        (pullbackOpenFrame (j K) (U K A).val ((J K)^t).sheaf
          (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t))) =
      ambientCompatibleFrameSection ((J₀ K)^t).sheaf (U₀ K A).val
        (originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t) := by
  let a := originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t
  let b := originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t
  have hA : ((J K)^t).sheafι.app (U K A).val
      (ambientCompatibleFrameSection ((J K)^t).sheaf (U K A).val a) = (u K A)^t :=
    actual_native_ideal_power_generator_frame_included_value (J K) (U K A) (u K A) hu
      (originalCobleDVRActualGammaAFrameRadius_generates K A) t
  have hB : ((J₀ K)^t).sheafι.app (U₀ K A).val
      (ambientCompatibleFrameSection ((J₀ K)^t).sheaf (U₀ K A).val b) = (u₀ K A)^t :=
    actual_native_ideal_power_generator_frame_included_value (J₀ K) (U₀ K A) (u₀ K A)
      (originalCobleDVRActualGammaAFrameRadius_old_regular K A)
      (original_coble_actual_GammaA_corrected_old_J_generator K A) t
  have hVal : ((J₀ K)^t).sheafι.app (U₀ K A).val (ambientCompatibleFrameSection ((J₀ K)^t).sheaf (U₀ K A).val b) =
      (j K).app (U K A).val (((J K)^t).sheafι.app (U K A).val
        (ambientCompatibleFrameSection ((J K)^t).sheaf (U K A).val a)) := by
    rw [hA,hB]
    exact (map_pow ((j K).app (U K A).val).hom (u K A) t).symm
  exact actual_native_regular_pulled_ideal_same_inclusion_frame_value (j K) ((J K)^t) ((J₀ K)^t)
    e he (U K A).val a b hVal

end EPIPaperISexticProj.E0AlgebraicSpecialization
