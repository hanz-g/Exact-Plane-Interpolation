import EPIPaperISexticOriginalCobleDVRSecondWBinaryGammaNativeSection
import EPIPaperISexticOriginalCobleActualGammaAOldJBinarySignedFrame
import EPIPaperISexticOriginalCobleDVRSecondWNativeSourceSignedIso
import EPIActualNativeDoublePullSectionLEMap

/-! Physical old J^t frame through actual old Γ→binary Γ,
then the same native included eBin/eNeg comparisons. The resulting
native W coefficient is the actual signed generator, exactly 1. -/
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
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (originalCobleStrictTransformIsoSource K).inv ≫ a K
private abbrev p := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev V (A : D K) := a K ⁻¹ᵁ (U₀ K A).val
private abbrev V' (A : D K) := originalCobleActualGammaABinaryPhysicalOpen K A
private abbrev N (t : ℕ) := ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev N' (t : ℕ) := ((originalCobleGammaBinaryOldIdeal K)^t).sheaf
private abbrev L (t : ℕ) := Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ))
private abbrev r (A : D K) (t : ℕ) := ambientCompatibleFrameSection (N K t) (U₀ K A).val
  (originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev eBin (t : ℕ) := Classical.choose (originalCobleGammaBinaryNativeOldJPowerIso_actual_atlas K t)
private abbrev eNeg (t : ℕ) := Classical.choose (actual_original_Coble_binary_J_power_is_negative_twist_over_structure K t)

def originalCobleActualWOldGammaToSignedSourceIso (t : ℕ) :
    (pullback (g K)).obj ((pullback (a K)).obj (N K t)) ≅ (pullback (p K)).obj (L K t) :=
  originalCobleDVRSecondW_pullback_old_via_binary_Gamma K (v K) (N K t) ≪≫
    (pullback (p K)).mapIso (eBin K t) ≪≫ (pullback (p K)).mapIso (eNeg K t).symm

theorem original_Coble_actual_W_old_Gamma_to_signed_generator
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (t : ℕ) (T : (W K).Opens) (hT : T ≤ g K ⁻¹ᵁ V K A) (hT' : T ≤ p K ⁻¹ᵁ V' K A) :
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
    (originalCobleActualWOldGammaToSignedSourceIso K t).hom.app T
      (actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K t)) (V K A) T hT
        (actualNativePullSectionLE (a K) (N K t) (U₀ K A).val (V K A) le_rfl (r K A t))) =
      actualNativePullSectionLE (p K) (L K t) (V' K A) T hT'
        (Proj.twistingSheaf.epiThinChartGenerator (-((20*t : ℕ) : ℤ)) (coordZ K) (coordZ_grade K) (V' K A) hZ) := by
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
  let z := Proj.twistingSheaf.epiThinChartGenerator (-((20*t : ℕ) : ℤ)) (coordZ K) (coordZ_grade K) (V' K A) hZ
  let q := originalCobleDVRSecondW_pullback_old_via_binary_Gamma K (v K) (N K t)
  let x := actualNativePullSectionLE (f K) (N K t) (U₀ K A).val (V' K A) le_rfl (r K A t)
  have hFrame : (eBin K t).hom.app (V' K A) x = (eNeg K t).hom.app (V' K A) z :=
    (congrArg ((eBin K t).hom.app (V' K A)).hom
      ((actual_native_pull_section_LE_full_preimage (f K) (N K t) (U₀ K A).val (r K A t)).trans
        (actual_pullback_open_frame_ambient_section (f K) (U₀ K A).val (N K t)
          (originalCobleActualGammaAOldIdealPowerPhysicalFrame K A t)).symm)).trans
      (original_Coble_actual_GammaA_old_J_power_binary_signed_frame K A e he t (eBin K t)
        (Classical.choose_spec (originalCobleGammaBinaryNativeOldJPowerIso_actual_atlas K t)) (eNeg K t)
        (Classical.choose_spec (actual_original_Coble_binary_J_power_is_negative_twist_over_structure K t)))
  have h₁ := original_Coble_actual_W_from_binary_Gamma_native_section K (v K)
    (N K t) (U₀ K A).val (V K A) (V' K A) T le_rfl hT le_rfl hT' (r K A t)
  have h₂ := actual_native_pull_section_LE_map (p K) (eBin K t).hom (V' K A) T hT' x
  have h₃ := actual_native_pull_section_LE_map (p K) (eNeg K t).inv (V' K A) T hT'
    ((eNeg K t).hom.app (V' K A) z)
  have h₄ : (eNeg K t).inv.app (V' K A) ((eNeg K t).hom.app (V' K A) z) = z :=
    congrArg (fun m : L K t ⟶ L K t => m.app (V' K A) z) (eNeg K t).hom_inv_id
  let b := (pullback (p K)).map (eBin K t).hom
  let c := (pullback (p K)).map (eNeg K t).inv
  change c.app T (b.app T (q.hom.app T _)) = _
  exact (congrArg (c.app T).hom ((congrArg (b.app T).hom h₁).trans
    (h₂.trans (congrArg (actualNativePullSectionLE (p K) (N' K t) (V' K A) T hT') hFrame)))).trans
    (h₃.trans (congrArg (actualNativePullSectionLE (p K) (L K t) (V' K A) T hT') h₄))

end EPIPaperISexticProj.E0AlgebraicSpecialization
