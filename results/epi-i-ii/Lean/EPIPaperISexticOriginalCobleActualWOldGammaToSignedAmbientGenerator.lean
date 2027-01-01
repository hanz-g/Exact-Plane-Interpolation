import EPIPaperISexticOriginalCobleDVRSecondWBinaryGammaNativeSection
import EPIPaperISexticOriginalCobleGammaAOldProductBinarySignedValue
import EPIActualNativeDoublePullSectionLEMap

/-! Physical old product through the actual binary comparison.
The signed frame has native coefficient H^d in the same pulled
O(6d-40q) before final W^q multiplication. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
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
private abbrev N (d q : ℕ) := product ((originalCobleOldExceptionalIdeal K)^(2*q)) (originalCobleOldActualPulledTwist K d)
private abbrev N' (d q : ℕ) := product ((originalCobleGammaBinaryOldIdeal K)^(2*q)) (gammaBinaryTwist K d)
private abbrev L (d q : ℕ) := originalCobleGammaP20SourceTwist K d (2*q)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
private abbrev r (A : D K) (hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d q : ℕ) :=
  ambientCompatibleFrameSection (N K d q) (U₀ K A).val
    (originalCobleActualGammaAOldPhysicalProductFrame K A hV d (2*q))
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev eBin (d q : ℕ) := Classical.choose (originalCobleGammaBinaryNativeOldTwistProductIso_actual_atlas K d (2*q))
private abbrev eSigned (d q : ℕ) := Classical.choose (actual_original_Coble_binary_J_power_twist_is_signed_twist K d (2*q))

def originalCobleActualWOldGammaToSignedAmbientRawIso (d q : ℕ) :
    (pullback (g K)).obj ((pullback (a K)).obj (N K d q)) ≅ (pullback (p K)).obj (L K d q) :=
  originalCobleDVRSecondW_pullback_old_via_binary_Gamma K (v K) (N K d q) ≪≫
    (pullback (p K)).mapIso (eBin K d q) ≪≫ (pullback (p K)).mapIso (eSigned K d q)

theorem original_Coble_actual_W_old_Gamma_to_signed_ambient_generator
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d q : ℕ)
    (T : (W K).Opens) (hT : T ≤ g K ⁻¹ᵁ V K A) (hT' : T ≤ p K ⁻¹ᵁ V' K A) :
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
    let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    (originalCobleActualWOldGammaToSignedAmbientRawIso K d q).hom.app T
      (actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V K A) T hT
        (actualNativePullSectionLE (a K) (N K d q) (U₀ K A).val (V K A) le_rfl (r K A hV d q))) =
      (p K).appLE (V' K A) T hT' (H^d) •
        actualNativePullSectionLE (p K) (L K d q) (V' K A) T hT'
          (Proj.twistingSheaf.epiThinChartGenerator (originalCobleGammaP20InDegree d (2*q))
            (coordZ K) (coordZ_grade K) (V' K A) hZ) := by
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
  let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let z := Proj.twistingSheaf.epiThinChartGenerator (originalCobleGammaP20InDegree d (2*q))
    (coordZ K) (coordZ_grade K) (V' K A) hZ
  let E := originalCobleDVRSecondW_pullback_old_via_binary_Gamma K (v K) (N K d q)
  let x := actualNativePullSectionLE (f K) (N K d q) (U₀ K A).val (V' K A) le_rfl (r K A hV d q)
  have hFrame : (eSigned K d q).hom.app (V' K A) ((eBin K d q).hom.app (V' K A) x) = H^d • z :=
    (congrArg (fun m => (eSigned K d q).hom.app (V' K A) ((eBin K d q).hom.app (V' K A) m))
      (actual_native_pull_section_LE_full_preimage (f K) (N K d q) (U₀ K A).val (r K A hV d q))).trans
      (original_Coble_actual_GammaA_old_product_binary_signed_value K A e he hV d (2*q))
  have h₁ := original_Coble_actual_W_from_binary_Gamma_native_section K (v K)
    (N K d q) (U₀ K A).val (V K A) (V' K A) T le_rfl hT le_rfl hT' (r K A hV d q)
  have h₂ := actual_native_pull_section_LE_map (p K) (eBin K d q).hom (V' K A) T hT' x
  have h₃ := actual_native_pull_section_LE_map (p K) (eSigned K d q).hom (V' K A) T hT'
    ((eBin K d q).hom.app (V' K A) x)
  let b := (pullback (p K)).map (eBin K d q).hom
  let c := (pullback (p K)).map (eSigned K d q).hom
  change c.app T (b.app T (E.hom.app T _)) = _
  exact (congrArg (c.app T).hom ((congrArg (b.app T).hom h₁).trans h₂)).trans
    (h₃.trans ((congrArg (actualNativePullSectionLE (p K) (L K d q) (V' K A) T hT') hFrame).trans
      (actual_native_pull_section_LE_smul (p K) (L K d q) (V' K A) T hT' (H^d) z)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
