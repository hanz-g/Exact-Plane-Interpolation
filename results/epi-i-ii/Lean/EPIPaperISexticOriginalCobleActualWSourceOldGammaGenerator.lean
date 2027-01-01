import EPIPaperISexticOriginalCobleDVRSecondWFromOldGammaNativeSection
import EPIPaperISexticOriginalCobleActualGammaAFirstOldIdealPowerFrame
import EPIActualNativeDoublePullSectionLEMap
import EPIActualNativePullbackSquareLESection

/-! The physical J^t generator through the exact original W source
comparison to old Γ, with the same actual canonical eOld. No unit
adjustment is made after restriction to any actual smaller W open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open EPI.ActualNativeRegularProductPullback EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev V₁ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev j := originalCobleDVROldToFirst K (v K)
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev M (t : ℕ) := ((J K)^t).sheaf
private abbrev N (t : ℕ) := ((J₀ K)^t).sheaf
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev V₂ (A : D K) := a K ⁻¹ᵁ (V₁ K A).val
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)

abbrev originalCobleActualGammaAFirstJPowerGeneratorSection
    (A : D K) (hu : IsRegular (u K A)) (t : ℕ) :=
  ambientCompatibleFrameSection (M K t) (U K A).val
    (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t)

abbrev originalCobleActualGammaAOldJPowerGeneratorSection (A : D K) (t : ℕ) :=
  ambientCompatibleFrameSection (N K t) (V₁ K A).val
    (originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t)

theorem original_Coble_actual_W_source_native_old_Gamma_generator
    (A : D K) (hu : IsRegular (u K A)) (t : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (W K).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val) (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (hu₃ : T ≤ w K ⁻¹ᵁ U₂)
    (hv₃ : T ≤ g K ⁻¹ᵁ V₂ K A) :
    (originalCobleDVRSecondWSourceIso_from_Gamma K (v K) t).hom.app T
      (actualNativePullSectionLE (w K) ((pullback (i K)).obj ((pullback (p K)).obj (M K t))) U₂ T hu₃
        (actualNativePullSectionLE (i K) ((pullback (p K)).obj (M K t)) U₁ U₂ hu₂
          (actualNativePullSectionLE (p K) (M K t) (U K A).val U₁ hu₁
            (originalCobleActualGammaAFirstJPowerGeneratorSection K A hu t)))) =
      actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K t)) (V₂ K A) T hv₃
        (actualNativePullSectionLE (a K) (N K t) (V₁ K A).val (V₂ K A) le_rfl
          (originalCobleActualGammaAOldJPowerGeneratorSection K A t)) := by
  let eOld := Classical.choose (originalCobleDVRFirst_actual_old_J_power_module_comparison K (v K) t)
  let s := originalCobleActualGammaAFirstJPowerGeneratorSection K A hu t
  let r := originalCobleActualGammaAOldJPowerGeneratorSection K A t
  let x := actualNativePullSectionLE (j K) (M K t) (U K A).val (V₁ K A).val le_rfl s
  let q := originalCobleDVRSecond_W_pullback_from_old_Gamma K (v K) (M K t)
  have hOld : eOld.hom.app (V₁ K A).val x = r :=
    (congrArg (eOld.hom.app (V₁ K A).val).hom
      ((actual_native_pull_section_LE_full_preimage (j K) (M K t) (U K A).val s).trans
        (actual_pullback_open_frame_ambient_section (j K) (U K A).val (M K t)
          (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t)).symm)).trans
          (original_coble_actual_GammaA_first_old_ideal_power_frame_value K A hu t eOld
            (Classical.choose_spec (originalCobleDVRFirst_actual_old_J_power_module_comparison K (v K) t)))
  have h₁ := original_Coble_actual_W_from_old_Gamma_native_section K (v K) (M K t)
    (U K A).val U₁ U₂ (V₁ K A).val (V₂ K A) T hu₁ hu₂ hu₃ le_rfl le_rfl hv₃ s
  have h₂ := actual_native_double_pull_section_LE_map (a K) (g K) eOld.hom
    (V₁ K A).val (V₂ K A) T le_rfl hv₃ x
  change ((pullback (g K)).map ((pullback (a K)).map eOld.hom)).app T
    (q.hom.app T _) = _
  exact (congrArg (((pullback (g K)).map ((pullback (a K)).map eOld.hom)).app T).hom h₁).trans
    (h₂.trans (congrArg (fun r' : Γ(N K t,(V₁ K A).val) =>
      actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K t)) (V₂ K A) T hv₃
        (actualNativePullSectionLE (a K) (N K t) (V₁ K A).val (V₂ K A) le_rfl r')) hOld))

end EPIPaperISexticProj.E0AlgebraicSpecialization
