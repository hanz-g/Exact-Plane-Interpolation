import EPIPaperISexticOriginalCobleGammaBinaryOldPlaneFrameFiniteValue
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductOldFrame
import EPIPaperISexticOriginalCobleActualGammaABinaryRadiusSameCoefficient
import EPIPaperISexticOriginalCobleDVRSecondWAmbientSignedComparison
import EPIActualNativePulledProductSectionCoefficient
import EPIPaperISexticOriginalCobleDVRActualGammaAOldResidualSameFrame

/-! The literal physical old product frame u₀^m times X₀^d,
pulled through the exact same-inclusion binary product and signed
P20^m comparisons, has coefficient H(y)^d in the binary signed
frame. The P20^m factor cancels as a native included ideal, not by
dividing after specialization at one of the marked points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeRegularProductPullback EPI.ActualNativePullbackSections
open EPI.ActualOpenModuleFrame EPI.SchemeActualIdealTimesModule
open Proj.twistingSheaf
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
private abbrev M (d : ℕ) := originalCobleOldActualPulledTwist K d
private abbrev N (d : ℕ) := gammaBinaryTwist K d
private abbrev P (d m : ℕ) := product ((J K)^m) (M K d)
private abbrev Q (d m : ℕ) := product ((Jb K)^m) (N K d)
private abbrev L (d m : ℕ) := originalCobleGammaP20SourceTwist K d m
private abbrev I (d m : ℕ) := originalCobleGammaP20PowerInsertion K d m
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev u₀ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A) (u K A)
private abbrev eBin (d m : ℕ) := Classical.choose (originalCobleGammaBinaryNativeOldTwistProductIso_actual_atlas K d m)
private abbrev eSigned (d m : ℕ) := Classical.choose (actual_original_Coble_binary_J_power_twist_is_signed_twist K d m)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)

abbrev originalCobleActualGammaAOldPhysicalProductFrame
    (A : D K) (hU : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d m : ℕ) :=
  originalCobleActualOldPhysicalMarkedProductFrame K (v K) (U K A) 0 hU (u K A)
    (originalCobleDVRActualGammaAFrameRadius_old_regular K A).left
    (original_coble_actual_GammaA_corrected_old_J_generator K A) d m

theorem original_Coble_actual_GammaA_old_product_binary_signed_value
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (hU : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d m : ℕ) :
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
    let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    (eSigned K d m).hom.app (V K A) ((eBin K d m).hom.app (V K A)
      (actualNativePullSection (f K) (P K d m) (U₀ K A).val
        (ambientCompatibleFrameSection (P K d m) (U₀ K A).val
          (originalCobleActualGammaAOldPhysicalProductFrame K A hU d m)))) =
      H^d • epiThinChartGenerator (originalCobleGammaP20InDegree d m) (coordZ K) (coordZ_grade K) (V K A) hZ := by
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
  let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let c := originalCobleGammaJDegreeOneCoeff K (V K A) (coordZ K) (coordZ_grade K) hZ
  let r := ambientCompatibleFrameSection (P K d m) (U₀ K A).val
    (originalCobleActualGammaAOldPhysicalProductFrame K A hU d m)
  let z := ambientCompatibleFrameSection (M K d) (U₀ K A).val
    (originalCobleActualOldPhysicalPlaneFrame K (U₀ K A).val 0 hU d)
  let s := (eBin K d m).hom.app (V K A)
    (actualNativePullSection (f K) (P K d m) (U₀ K A).val r)
  let z₀ := epiThinChartGenerator (originalCobleGammaP20OutDegree d) (coordZ K) (coordZ_grade K) (V K A) hZ
  let z₁ := epiThinChartGenerator (originalCobleGammaP20InDegree d m) (coordZ K) (coordZ_grade K) (V K A) hZ
  have hr : (productι ((J K)^m) (M K d)).app (U₀ K A).val r = (u₀ K A)^m • z :=
    original_Coble_actual_old_physical_marked_product_frame_included_value K (v K) (U K A) 0 hU (u K A)
      (originalCobleDVRActualGammaAFrameRadius_old_regular K A).left
      (original_coble_actual_GammaA_corrected_old_J_generator K A) d m
  have hIncl := actual_native_pulled_product_included_section_coefficient (f K) ((J K)^m) ((Jb K)^m)
    (M K d) (N K d) (eBin K d m) (originalCobleGammaBinaryNativeOldPlaneTwistIso K d)
    (Classical.choose_spec (originalCobleGammaBinaryNativeOldTwistProductIso_actual_atlas K d m))
      (U₀ K A).val r z ((u₀ K A)^m) hr
  have hc : (f K).app (U₀ K A).val ((u₀ K A)^m) = c^m :=
    (map_pow ((f K).app (U₀ K A).val).hom (u₀ K A) m).trans
      (congrArg (·^m) (original_Coble_actual_GammaA_old_radius_native_binary_coefficient K A e he))
  have hz : (originalCobleGammaBinaryNativeOldPlaneTwistIso K d).hom.app (V K A)
      (actualNativePullSection (f K) (M K d) (U₀ K A).val z) = H^d • z₀ :=
    original_Coble_actual_binary_old_plane_frame_finite_value K (U₀ K A).val hU hZ d
  have h₁ : (productι ((Jb K)^m) (N K d)).app (V K A) s = c^m • (H^d • z₀) :=
    hIncl.trans (congrArg₂ (· • ·) hc hz)
  have h₂ : (eSigned K d m).hom ≫ I K d m = productι ((Jb K)^m) (N K d) :=
    Classical.choose_spec (actual_original_Coble_binary_J_power_twist_is_signed_twist K d m)
  have h₃ := original_Coble_Gamma_P20_power_insertion_on_degree_one_chart K d m (V K A) (coordZ K) (coordZ_grade K) hZ
  apply actual_native_same_product_inclusion_app_injective ((Jb K)^m) (N K d) (L K d m)
    (eSigned K d m) (I K d m) h₂ (V K A)
  exact (congrArg (fun z : Q K d m ⟶ N K d => z.app (V K A) s) h₂).trans
    (h₁.trans ((show c^m • (H^d • z₀) = H^d • (c^m • z₀) by rw [smul_smul,smul_smul,mul_comm]).trans
      ((congrArg (H^d • ·) h₃.symm).trans ((I K d m).app_smul (H^d) z₁).symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
