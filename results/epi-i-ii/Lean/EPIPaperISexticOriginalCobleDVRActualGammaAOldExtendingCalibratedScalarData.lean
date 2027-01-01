import EPIPaperISexticOriginalCobleDVRSecondRawTargetOldFrameScalar
import EPIPaperISexticOriginalCobleOldSexticPowerAmbientValue
import EPIPaperISexticOriginalCobleDVRActualGammaAOldCanonicalOuterIncluded
import EPIPaperISexticOriginalCobleOldDoubleProductDegreeCastAmbientScalar
import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPhysicalProductFrame

/-! The actual global old extending-target comparison sends the same raw physical target frame to the single whole-plane cut scalar times α^q on the canonical original varpi-coordinate frame. -/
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

def originalCobleActualGammaARawTotalTargetFrame (d : ℕ) :
    O (V K).toScheme ≅ (B K d).restrict (V K).ι :=
  let a := originalCobleActualGammaAFirstPhysicalProductFrame K (A₀ K) d (2*q d)
  let R := original_Coble_native_second_raw_target_section K (v K) (U K) (Q K).s (r K).domain d (q d) a
  frameIso (B K d) (V K) R.value R.basis

def originalCobleActualOldExtendingCalibratedIso (d : ℕ)
    (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d))
    (e : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ)) :
    (pullback (j K)).obj (B K d) ≅ M K (n d : ℤ) :=
  A.outerIso ≪≫ (originalCobleOldActualDoubleProductDegreeCast K (q d) (d : ℤ)
    ((n d : ℤ)+((6*q d : ℕ):ℤ)) (hd d)) ≪≫ e

end EPIPaperISexticProj.E0AlgebraicSpecialization
