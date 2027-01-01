import EPIPaperISexticOriginalCobleActualGammaAFirstOldIdealPowerFrame
import EPIPaperISexticOriginalCobleActualGammaABinaryRadiusSameCoefficient
import EPIPaperISexticOriginalCobleGammaJPowerSignedFrameInclusion
import EPIPaperISexticOriginalCobleGammaBinaryNativeOldPowersActualAtlas

/-! Exact physical old J^t frame after the genuine binary pullback:
the actual eBin and eNeg carry it to the literal signed chart
generator, with no scalar factor. All e are same-inclusion native
isos, including the canonical choices in the W source. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePulledFrameUnit EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualPullbackOpenFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev f := (originalCobleStrictTransformIsoSource K).inv ≫ originalCobleActualStrictTransformInclusion K
private abbrev V (A : D K) := originalCobleActualGammaABinaryPhysicalOpen K A
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev Jb := originalCobleGammaBinaryOldIdeal K
private abbrev n (t : ℕ) : ℤ := -((20*t : ℕ) : ℤ)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev u₀ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A) (u K A)

theorem original_Coble_actual_GammaA_old_J_power_binary_signed_frame
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (t : ℕ)
    (eBin : (pullback (f K)).obj ((J K)^t).sheaf ≅ ((Jb K)^t).sheaf)
    (hBin : eBin.hom ≫ ((Jb K)^t).sheafι = nativePulledIncludedIdeal (f K) ((J K)^t))
    (eNeg : Proj.twistingSheaf (grade K) (n t) ≅ ((Jb K)^t).sheaf)
    (hNeg : eNeg.hom ≫ ((Jb K)^t).sheafι = originalCobleGammaP20PowerToStructure K t) :
    let b := originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
    eBin.hom.app (V K A) (ambientCompatibleFrameSection ((pullback (f K)).obj ((J K)^t).sheaf) (V K A)
      (pullbackOpenFrame (f K) (U₀ K A).val ((J K)^t).sheaf b)) =
      eNeg.hom.app (V K A)
        (Proj.twistingSheaf.epiThinChartGenerator (n t) (coordZ K) (coordZ_grade K) (V K A) hZ) := by
  let b := originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
  let p₀ := ambientCompatibleFrameSection ((pullback (f K)).obj ((J K)^t).sheaf) (V K A)
      (pullbackOpenFrame (f K) (U₀ K A).val ((J K)^t).sheaf b)
  have hA : ((J K)^t).sheafι.app (U₀ K A).val
      (ambientCompatibleFrameSection ((J K)^t).sheaf (U₀ K A).val b) = (u₀ K A)^t :=
    actual_native_ideal_power_generator_frame_included_value (J K) (U₀ K A) (u₀ K A)
      (originalCobleDVRActualGammaAFrameRadius_old_regular K A)
      (original_coble_actual_GammaA_corrected_old_J_generator K A) t
  have hB : ((Jb K)^t).sheafι.app (V K A) (eBin.hom.app (V K A) p₀) =
      ((f K).app (U₀ K A).val (u₀ K A))^t :=
    (congrArg (fun z : (pullback (f K)).obj ((J K)^t).sheaf ⟶
      SheafOfModules.unit (Proj (grade K)).ringCatSheaf => z.app (V K A) p₀) hBin).trans
      ((actual_native_pulled_included_ideal_value_of_frame (f K) ((J K)^t) (U₀ K A).val b).trans
        ((congrArg ((f K).app (U₀ K A).val).hom hA).trans (map_pow ((f K).app (U₀ K A).val).hom _ t)))
  have hC := original_Coble_actual_GammaA_old_radius_native_binary_coefficient K A e he
  have hD := original_Coble_binary_J_power_signed_frame_inclusion K t (V K A) (coordZ K)
    (coordZ_grade K) hZ eNeg hNeg
  apply ((Jb K)^t).sheafι_app_injective (V K A)
  exact hB.trans ((congrArg (·^t) hC).trans hD.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
