import EPIPaperISexticOriginalCobleGammaBinaryOldPlaneTwistCoordinate
import EPIPaperISexticOriginalCobleOldPhysicalPlaneCanonicalFrame
import EPIPaperISexticOriginalCobleGammaFormAFiniteSection

/-! On the actual chosen physical binary inverse-image open, the
old actual plane coordinate frame becomes H(y)^d times the actual
signed finite binary generator of O(6d), with H=original form A/Z^6.
No choice of scale in either native frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit EPI.ActualNativeSectionSubopenFrame
open EPI.ProjSignedHomogeneousShift EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev f := (originalCobleStrictTransformIsoSource K).inv ≫ originalCobleActualStrictTransformInclusion K
private abbrev p := originalCobleGluedOldProjection K
private abbrev O₀ := OriginalCobleGluedOldArm K
private abbrev G := grade K
private abbrev L (d : ℕ) := gammaBinaryTwist K d
private abbrev M (d : ℕ) := originalCobleOldActualPulledTwist K d
private abbrev Z := Proj.basicOpen (G K) (coordZ K)
private abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)

theorem original_Coble_actual_binary_old_plane_frame_finite_value
    (U : (O₀ K).Opens) (hU : U ≤ p K ⁻¹ᵁ X₀ K)
    (hZ : f K ⁻¹ᵁ U ≤ Z K) (d : ℕ) :
    let V := f K ⁻¹ᵁ U
    let h := (Proj (G K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    (originalCobleGammaBinaryNativeOldPlaneTwistIso K d).hom.app V
      (actualNativePullSection (f K) (M K d) U
        (ambientCompatibleFrameSection (M K d) U (originalCobleActualOldPhysicalPlaneFrame K U 0 hU d))) =
      h^d • Proj.twistingSheaf.epiThinChartGenerator ((6*d : ℕ) : ℤ) (coordZ K) (coordZ_grade K) V hZ := by
  let V := f K ⁻¹ᵁ U
  let t : Γ(M K d,⊤) := actualNativePullSection (p K) (gammaTargetTwist K d) ⊤
    (gammaTargetCoordinateFrame K 0 d ⊤)
  let E := originalCobleGammaBinaryNativeOldPlaneTwistIso K d
  let Q := (pullback (f K)).obj (M K d)
  let r := (Proj (G K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  have h₀ : ambientCompatibleFrameSection (M K d) U (originalCobleActualOldPhysicalPlaneFrame K U 0 hU d) =
      (M K d).presheaf.map U.leTop.op t :=
    actual_signed_positive_pulled_chart_frame_is_global_power (p K) d (MvPolynomial.X 0)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 0)) U hU
  have h₁ : actualNativePullSection (f K) (M K d) U ((M K d).presheaf.map U.leTop.op t) =
      Q.presheaf.map V.leTop.op (actualNativePullSection (f K) (M K d) ⊤ t) :=
    actualNativePullSection_restrict (f K) (M K d) U.leTop t
  have h₂ : E.hom.app ⊤ (actualNativePullSection (f K) (M K d) ⊤ t) =
      originalCobleSexticSourcePowerFrame K 0 d ⊤ :=
    original_Coble_actual_binary_old_plane_twist_global_coordinate K d 0
  have h₃ : E.hom.app V (Q.presheaf.map V.leTop.op (actualNativePullSection (f K) (M K d) ⊤ t)) =
      (L K d).presheaf.map V.leTop.op (E.hom.app ⊤ (actualNativePullSection (f K) (M K d) ⊤ t)) :=
    ConcreteCategory.congr_hom (E.hom.mapPresheaf.naturality V.leTop.op) _
  have h₄ : (L K d).presheaf.map V.leTop.op (originalCobleSexticSourcePowerFrame K 0 d ⊤) =
      originalCobleSexticSourcePowerFrame K 0 d V :=
    homogeneousFrame_restrict (G K) _ V.leTop
  have h₅ := original_coble_Gamma_formA_power_signed_finite_frame K d
  let z := Proj.twistingSheaf.epiThinChartGenerator ((6*d : ℕ):ℤ) (coordZ K) (coordZ_grade K) (Z K) le_rfl
  have hF : ambientCompatibleFrameSection (L K d) (Z K)
      (signedNativeChartFrame (G K) (coordZ_grade K) (Z K) le_rfl ((6*d : ℕ):ℤ)) = z := by
    unfold signedNativeChartFrame
    exact actual_section_frame_ambient_value _ _ _ _
  have hZ₁ : originalCobleSexticSourcePowerFrame K 0 d (Z K) =
      (originalCobleGammaFormA_Z_section K)^d • z :=
    h₅.trans (congrArg ((originalCobleGammaFormA_Z_section K)^d • ·) hF)
  have hZ₂ : (L K d).presheaf.map (homOfLE hZ).op (originalCobleSexticSourcePowerFrame K 0 d (Z K)) =
      originalCobleSexticSourcePowerFrame K 0 d V := homogeneousFrame_restrict (G K) _ (homOfLE hZ)
  have hZ₃ : (L K d).presheaf.map (homOfLE hZ).op ((originalCobleGammaFormA_Z_section K)^d • z) =
      r^d • Proj.twistingSheaf.epiThinChartGenerator ((6*d : ℕ):ℤ) (coordZ K) (coordZ_grade K) V hZ := by
    dsimp only [z,r]
    rw [(L K d).map_smul (homOfLE hZ),Proj.twistingSheaf.res_epiThinChartGenerator,map_pow]
  exact (congrArg (E.hom.app V).hom ((congrArg (actualNativePullSection (f K) (M K d) U) h₀).trans h₁)).trans
    (h₃.trans ((congrArg ((L K d).presheaf.map V.leTop.op).hom h₂).trans
      (h₄.trans (hZ₂.symm.trans ((congrArg ((L K d).presheaf.map (homOfLE hZ).op).hom hZ₁).trans hZ₃)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
