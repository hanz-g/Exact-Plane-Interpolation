import EPIPaperISexticOriginalCobleDVRSecondWFromOldGammaNativeSection
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductFrameOldScalar
import EPIPaperICobleWholePlaneXZeroScalarChain
import EPIPaperISexticOriginalCobleGammaAOldProductBinarySignedValue
import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPhysicalProductFrame
import EPIActualNativeDoublePullSectionLEMap
import EPIActualNativePullbackSquareLESection

/-! The actual raw W ambient native frame is the canonical old Γ frame multiplied by the same structural whole-plane X0 scalar. No branchwise choice and no coefficient-one assertion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWholePlaneXZeroConstants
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
private abbrev M (d q : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K (v K) d (2*q)
private abbrev N (d q : ℕ) := product ((J₀ K)^(2*q)) (originalCobleOldActualPulledTwist K d)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev V₂ (A : D K) := a K ⁻¹ᵁ (V₁ K A).val
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)

abbrev originalCobleActualGammaAFirstProductGeneratorSection (A : D K) (d q : ℕ) :=
  ambientCompatibleFrameSection (M K d q) (U K A).val
    (originalCobleActualGammaAFirstPhysicalProductFrame K A d (2*q))

abbrev originalCobleActualGammaAOldProductGeneratorSection (A : D K)
    (hV : (V₁ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d q : ℕ) :=
  ambientCompatibleFrameSection (N K d q) (V₁ K A).val
    (originalCobleActualGammaAOldPhysicalProductFrame K A hV d (2*q))

theorem original_Coble_actual_W_ambient_native_old_Gamma_generator_scalar
    (A : D K) (hV : (V₁ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (W K).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val) (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (hu₃ : T ≤ w K ⁻¹ᵁ U₂)
    (hv₃ : T ≤ g K ⁻¹ᵁ V₂ K A) :
    (originalCobleDVRSecondWAmbientIso_from_Gamma K (v K) d q).hom.app T
      (actualNativePullSectionLE (w K) ((pullback (i K)).obj ((pullback (p K)).obj (M K d q))) U₂ T hu₃
        (actualNativePullSectionLE (i K) ((pullback (p K)).obj (M K d q)) U₁ U₂ hu₂
          (actualNativePullSectionLE (p K) (M K d q) (U K A).val U₁ hu₁
            (originalCobleActualGammaAFirstProductGeneratorSection K A d q)))) =
      (originalCobleSecondWToK K (v K)).appLE ⊤ T le_top
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) •
      actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃
        (actualNativePullSectionLE (a K) (N K d q) (V₁ K A).val (V₂ K A) le_rfl
          (originalCobleActualGammaAOldProductGeneratorSection K A hV d q)) := by
  let eOld := Classical.choose (originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso K (v K) d (2*q))
  let s := originalCobleActualGammaAFirstProductGeneratorSection K A d q
  let r := originalCobleActualGammaAOldProductGeneratorSection K A hV d q
  let x := actualNativePullSectionLE (j K) (M K d q) (U K A).val (V₁ K A).val le_rfl s
  let E := originalCobleDVRSecond_W_pullback_from_old_Gamma K (v K) (M K d q)
  let ellold := originalCobleActualOldXzeroFrameScalarOn K (V₁ K A).val hV d
  have hOld : eOld.hom.app (V₁ K A).val x = ellold • r :=
    (congrArg (eOld.hom.app (V₁ K A).val).hom
      ((actual_native_pull_section_LE_full_preimage (j K) (M K d q) (U K A).val s).trans
        (actual_pullback_open_frame_ambient_section (j K) (U K A).val (M K d q)
          (originalCobleActualGammaAFirstPhysicalProductFrame K A d (2*q))).symm)).trans
          (original_coble_actual_first_marked_product_Xzero_frame_on_old_scalar K (v K) (U K A)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0))
            (original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (originalCobleActualGammaAFiniteEulerChart K).t (A.α*A.y))
            hV (u K A) (original_coble_actual_GammaA_first_radius_is_regular K A).left
            (originalCobleDVRActualGammaAFrameRadius_old_regular K A).left
            (originalCobleDVRActualGammaAFrameRadius_generates K A)
            (original_coble_actual_GammaA_corrected_old_J_generator K A) d (2*q) eOld
            (Classical.choose_spec (originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso K (v K) d (2*q))))
  have h₁ := original_Coble_actual_W_from_old_Gamma_native_section K (v K) (M K d q)
    (U K A).val U₁ U₂ (V₁ K A).val (V₂ K A) T hu₁ hu₂ hu₃ le_rfl le_rfl hv₃ s
  have h₂ := actual_native_double_pull_section_LE_map (a K) (g K) eOld.hom
    (V₁ K A).val (V₂ K A) T le_rfl hv₃ x
  let rG := actualNativePullSectionLE (a K) (N K d q) (V₁ K A).val (V₂ K A) le_rfl r
  let rW := actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃ rG
  let ellG := (a K).appLE (V₁ K A).val (V₂ K A) le_rfl ellold
  let ellW := (g K).appLE (V₂ K A) T hv₃ ellG
  let ρ := originalCobleDVRSecondCentralToOld K (v K)
  let c := Proj.toSpecCoeff (planeGrade K)
  have hOver : ((g K≫a K)≫p₀ K)≫c=originalCobleSecondWToK K (v K) :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z => z≫originalCobleDVROldCoefficientProjection K)
        (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K (v K)).w.symm).trans
          (Category.assoc (w K) ρ (originalCobleDVROldCoefficientProjection K)))
  have hell : ellW=(originalCobleSecondWToK K (v K)).appLE ⊤ T le_top
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) :=
    actual_plane_Xzero_scalar_chain K (p₀ K) (a K) (g K) (originalCobleSecondWToK K (v K))
      hOver (V₁ K A).val (V₂ K A) T hV le_rfl hv₃ (originalCobleActualPlaneCutXzeroScalar K d)
  have hG : actualNativePullSectionLE (a K) (N K d q) (V₁ K A).val (V₂ K A) le_rfl (ellold • r)=ellG • rG :=
    actual_native_pull_section_LE_smul (a K) (N K d q) (V₁ K A).val (V₂ K A) le_rfl ellold r
  have hW : actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃ (ellG • rG)=ellW • rW :=
    actual_native_pull_section_LE_smul (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃ ellG rG
  change ((pullback (g K)).map ((pullback (a K)).map eOld.hom)).app T
    (E.hom.app T _) = _
  exact (congrArg (((pullback (g K)).map ((pullback (a K)).map eOld.hom)).app T).hom h₁).trans
    (h₂.trans ((congrArg (fun r' : Γ(N K d q,(V₁ K A).val) =>
      actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃
        (actualNativePullSectionLE (a K) (N K d q) (V₁ K A).val (V₂ K A) le_rfl r')) hOld).trans
      ((congrArg (actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃) hG).trans
        (hW.trans (congrArg (fun μ => μ • rW) hell)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
