import EPIPaperISexticOriginalCobleDVRActualGammaAOldExtendingCalibratedScalarData

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenModuleFrame EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev U₀ := originalCobleDVRSecondAffineOldOpen K (v K) (U K)
private abbrev r := originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K)
private abbrev V := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev S := OriginalCobleGluedOldArm K
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev j := originalCobleDVRSecondCentralOldInclusion K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev ρ := originalCobleDVRSecondAffineReduction K (v K) (U K)
private abbrev g := (ρ K) (Q K).s.val
private abbrev α := (ρ K) (originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α)
private abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev B₀ (q : ℕ) (n : ℤ) := product ((D K)^q) (product ((J K)^(2*q)) (M K n))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev n (d : ℕ) := d%6
private abbrev q (d : ℕ) := d/6
private theorem hd (d : ℕ) : (d : ℤ)=(n d : ℤ)+((6*q d : ℕ):ℤ) :=
  (congrArg (fun d : ℕ => (d : ℤ)) (Nat.mod_add_div d 6).symm).trans (Nat.cast_add (n d) (6*q d))

theorem original_coble_actual_GammaA_old_raw_outer_frame_scalar
    (d : ℕ) (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d)) :
    let hV := (originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage K (v K) (r K)).ge
    let hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
    A.outerIso.hom.app (U₀ K).val
      (ambientCompatibleFrameSection ((pullback (j K)).obj (B K d)) (U₀ K).val
        (restrictedPulledProductFrame (j K) (B K d) (V K) (U₀ K).val hV
          (originalCobleActualGammaARawTotalTargetFrame K d))) =
      originalCobleActualOldXzeroFrameScalarOn K (U₀ K).val hP d •
      ambientCompatibleFrameSection (B₀ K (q d) (d : ℤ)) (U₀ K).val
        (originalCobleActualGammaAOldCanonicalExtendingFrame K d (q d)) := by
  let hX : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ originalCobleDVRPlaneGrading K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0)
  let hU := original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (C K).t ((A₀ K).α*(A₀ K).y)
  let hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
  let hJ := originalCobleDVRActualGammaAFrameRadius_generates K (A₀ K)
  let hJ₀ := original_coble_actual_GammaA_corrected_old_J_generator K (A₀ K)
  let hu := (original_coble_actual_GammaA_first_radius_is_regular K (A₀ K)).left
  let hu₀ := (originalCobleDVRActualGammaAFrameRadius_old_regular K (A₀ K)).left
  let hΓ := (original_coble_actual_GammaA_corrected_old_Gamma_generator K (A₀ K) (Q K)).1
  let hg := (original_coble_actual_GammaA_corrected_old_Gamma_generator K (A₀ K) (Q K)).2.left
  exact original_coble_actual_raw_second_target_Xzero_frame_scalar K (v K) (r K) hX hU hP
    (u K) hu hu₀ hJ hJ₀ hg hΓ d (q d) A

end EPIPaperISexticProj.E0AlgebraicSpecialization
