import EPIPaperISexticOriginalCobleDVRActualGammaAOldExtendingCalibratedScalarCastIncluded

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

theorem original_coble_actual_GammaA_old_canonical_sextic_frame_scalar
    (d : ℕ)
    (e : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ))
    (he : e.hom≫originalCobleOldNativePulledSexticPower K (q d) (n d)=
      doubleProductι ((J K)^(2*q d)) ((D K)^(q d)) (M K ((n d : ℤ)+((6*q d : ℕ):ℤ)))) :
    let hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
    let w := ambientCompatibleFrameSection (B₀ K (q d) (d : ℤ)) (U₀ K).val
      (originalCobleActualGammaAOldCanonicalExtendingFrame K d (q d))
    let e' := originalCobleOldActualDoubleProductDegreeCast K (q d) (d : ℤ)
      ((n d : ℤ)+((6*q d : ℕ):ℤ)) (hd d) ≪≫ e
    e'.hom.app (U₀ K).val w =
      (α K)^(q d) • ambientCompatibleFrameSection (M K (n d : ℤ)) (U₀ K).val
        (originalCoblePulledSexticPowerFramedData K (p₀ K) (q d) (n d) 0 (U₀ K).val hP).sourceFrame := by
  let hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
  let w := ambientCompatibleFrameSection (B₀ K (q d) (d : ℤ)) (U₀ K).val
    (originalCobleActualGammaAOldCanonicalExtendingFrame K d (q d))
  let d' : ℤ := (n d : ℤ)+((6*q d : ℕ):ℤ)
  let z := (originalCobleOldActualDoubleProductDegreeCast K (q d) (d : ℤ) d' (hd d)).hom.app (U₀ K).val w
  have hRes := (original_coble_actual_GammaA_residual_in_same_old_sextic_frame K (A₀ K) (Q K)).1
  exact original_coble_old_sextic_power_ambient_value K (q d) (n d) e he
    (U₀ K).val hP (α K) (ρ K (u K)) (g K) hRes z (original_coble_actual_GammaA_old_canonical_cast_included_frame K d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
