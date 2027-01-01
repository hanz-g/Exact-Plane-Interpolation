import EPIPaperISexticOriginalCobleOldPulledTwistRawTensorFrames
import EPISchemeActualIdealTimesModuleTensorSheafificationIso

/-! The actual sheafification-tensor comparison, on the very same
original old surface and pulled twisting module, for both original ideals. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry TensorProduct

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev M (n : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)
private abbrev P (F : (Y K).Modules) : PresheafOfModulesOfCommRing.{u} (Y K).sheaf.obj := F.val
private abbrev Sh := PresheafOfModules.sheafification (𝟙 (Y K).ringCatSheaf.obj)
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K

/-- The real tensor of the original strict-transform ideal module with the
real pulled twist, expressed by its defining sheafification. -/
def originalCobleOld_strictTransform_tensor_pulledTwist_iso (n : ℤ) :
    (Sh K).obj (MonoidalCategory.tensorObj (C := PresheafOfModulesOfCommRing.{u} (Y K).sheaf.obj)
      (P K (D K).sheaf) (P K (M K n))) ≅
      (idealTimesModule (D K) (M K n)).toSheafOfModules := by
  let f := tensorSheafificationComparison (D K) (M K n)
  have h : IsIso f := isIso_tensorSheafificationComparison (D K) (M K n)
    (originalCobleOld_pulled_twist_subordinate_scalar_basis K n)
  exact @asIso _ _ _ _ f h

/-- The same canonical map, for every power of the actual old exceptional
ideal, not the dual of that ideal. -/
def originalCobleOld_exceptionalPower_tensor_pulledTwist_iso (n : ℤ) (t : ℕ) :
    (Sh K).obj (MonoidalCategory.tensorObj (C := PresheafOfModulesOfCommRing.{u} (Y K).sheaf.obj)
      (P K ((J K)^t).sheaf) (P K (M K n))) ≅
      (idealTimesModule ((J K)^t) (M K n)).toSheafOfModules := by
  let f := tensorSheafificationComparison ((J K)^t) (M K n)
  have h : IsIso f := isIso_tensorSheafificationComparison ((J K)^t) (M K n)
    (originalCobleOld_pulled_twist_subordinate_scalar_basis K n)
  exact @asIso _ _ _ _ f h

end EPIPaperISexticProj.E0AlgebraicSpecialization
