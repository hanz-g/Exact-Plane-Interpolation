import EPIPaperISexticOriginalCobleDVRActualGammaAOldExtendingCalibratedScalarRawOuter
import EPIPaperISexticOriginalCobleDVRActualGammaAOldExtendingCalibratedScalarCanonicalSextic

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

theorem original_coble_actual_GammaA_old_extending_calibrated_scalar_value
    (d : ℕ) (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d))
    (e : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ))
    (he : e.hom≫originalCobleOldNativePulledSexticPower K (q d) (n d)=
      doubleProductι ((J K)^(2*q d)) ((D K)^(q d)) (M K ((n d : ℤ)+((6*q d : ℕ):ℤ)))) :
    let hV := (originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage K (v K) (r K)).ge
    let hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
    (originalCobleActualOldExtendingCalibratedIso K d A e).hom.app (U₀ K).val
      (ambientCompatibleFrameSection ((pullback (j K)).obj (B K d)) (U₀ K).val
        (restrictedPulledProductFrame (j K) (B K d) (V K) (U₀ K).val hV
          (originalCobleActualGammaARawTotalTargetFrame K d))) =
      (originalCobleActualOldXzeroFrameScalarOn K (U₀ K).val hP d * (α K)^(q d)) •
      ambientCompatibleFrameSection (M K (n d : ℤ)) (U₀ K).val
        (originalCoblePulledSexticPowerFramedData K (p₀ K) (q d) (n d) 0 (U₀ K).val hP).sourceFrame := by
  let hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
  have hOld := original_coble_actual_GammaA_old_raw_outer_frame_scalar K d A
  have hF := original_coble_actual_GammaA_old_canonical_sextic_frame_scalar K d e he
  let e' := originalCobleOldActualDoubleProductDegreeCast K (q d) (d : ℤ)
    ((n d : ℤ)+((6*q d : ℕ):ℤ)) (hd d) ≪≫ e
  let ellold := originalCobleActualOldXzeroFrameScalarOn K (U₀ K).val hP d
  exact (congrArg (e'.hom.app (U₀ K).val).hom hOld).trans
    ((e'.hom.app_smul _ _).trans
      ((congrArg (ellold • ·) hF).trans (smul_smul _ _ _)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
