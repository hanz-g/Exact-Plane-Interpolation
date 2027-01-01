import EPIPaperISexticOriginalCobleDVRActualGammaAOldResidualSameFrame
import EPIPaperISexticOriginalCobleDVRSecondOldPhysicalOuterProductFrame
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductOldFrame
import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteCentralPair
/-! Independently own the literal canonical old extending frame
before the actual degree cast or F^q map. Included value is exactly
u^(2q)g^q on the same original physical plane frame. No plane-cut
scalar nor old target comparison is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev V := originalCobleDVRSecondAffineOldOpen K (v K) (U K)
private abbrev r := originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev ρ := originalCobleDVRSecondAffineReduction K (v K) (U K)
private abbrev g := (ρ K) (Q K).s.val
private abbrev hP := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
private abbrev hJ := original_coble_actual_GammaA_corrected_old_J_generator K (A₀ K)
private abbrev hu := (originalCobleDVRActualGammaAFrameRadius_old_regular K (A₀ K)).left
private abbrev hΓ := (original_coble_actual_GammaA_corrected_old_Gamma_generator K (A₀ K) (Q K)).1
private abbrev hg := (original_coble_actual_GammaA_corrected_old_Gamma_generator K (A₀ K) (Q K)).2.left
private abbrev M (d : ℕ) := originalCobleOldActualPulledTwist K d
private abbrev B (d q : ℕ) := originalCobleOldActualExtendingProduct K d q
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleActualGammaAOldCanonicalExtendingFrame (d q : ℕ) :
    O (V K).val.toScheme ≅ (B K d q).restrict (V K).val.ι :=
  originalCobleActualOldPhysicalExtendingOuterFrame K (v K) (r K) d q (hg K) (hΓ K)
    (originalCobleActualOldPhysicalMarkedProductFrame K (v K) (U K) 0 (hP K) (u K) (hu K) (hJ K) d (2*q))

theorem original_coble_actual_GammaA_old_canonical_extending_included_scalar
    (d q : ℕ) :
    (doubleProductι ((J K)^(2*q)) ((D K)^q) (M K d)).app (V K).val
      (ambientCompatibleFrameSection (B K d q) (V K).val
        (originalCobleActualGammaAOldCanonicalExtendingFrame K d q)) =
      ((ρ K (u K))^(2*q)*(g K)^q) • ambientCompatibleFrameSection (M K d) (V K).val
        (originalCobleActualOldPhysicalPlaneFrame K (V K).val 0 (hP K) d) := by
  let b := originalCobleActualOldPhysicalMarkedProductFrame K (v K) (U K) 0 (hP K) (u K) (hu K) (hJ K) d (2*q)
  let w := ambientCompatibleFrameSection (B K d q) (V K).val
    (originalCobleActualGammaAOldCanonicalExtendingFrame K d q)
  let t := ambientCompatibleFrameSection (M K d) (V K).val
    (originalCobleActualOldPhysicalPlaneFrame K (V K).val 0 (hP K) d)
  have hB := original_Coble_actual_old_physical_marked_product_frame_included_value
    K (v K) (U K) 0 (hP K) (u K) (hu K) (hJ K) d (2*q)
  have hC := original_Coble_actual_old_physical_extending_outer_frame_inclusion
    K (v K) (r K) d q (hg K) (hΓ K) b
  let f := productι ((J K)^(2*q)) (M K d)
  change f.app (V K).val ((productι ((D K)^q) (product ((J K)^(2*q)) (M K d))).app (V K).val w)=_
  exact (congrArg (f.app (V K).val).hom hC).trans
    ((f.app_smul _ _).trans ((congrArg ((g K)^q • ·) hB).trans
      ((smul_smul _ _ _).trans (congrArg (· • t) (mul_comm _ _)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
