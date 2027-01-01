import EPIPaperISexticOriginalCobleOldPulledTwistTensorIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-! Thin readback into the actual named public site tensor, not into a
replacement line or a different old surface. No monoidal scheme wrapper. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev M (n : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K

/-- The public named tensor of the actual Γ ideal with the actual pulled
plane twist, canonically identified with the actual product module. -/
def originalCobleOld_strictTransform_named_site_tensor_iso (n : ℤ) :
    TauCeti.SheafOfModules.tensorProduct (Y K).sheaf (D K).sheaf (M K n) ≅
      (idealTimesModule (D K) (M K n)).toSheafOfModules :=
  TauCeti.SheafOfModules.tensorProductIso (Y K).sheaf (D K).sheaf (M K n) ≪≫
    originalCobleOld_strictTransform_tensor_pulledTwist_iso K n

/-- The same named tensor readback for the actual old exceptional powers. -/
def originalCobleOld_exceptionalPower_named_site_tensor_iso (n : ℤ) (t : ℕ) :
    TauCeti.SheafOfModules.tensorProduct (Y K).sheaf ((J K)^t).sheaf (M K n) ≅
      (idealTimesModule ((J K)^t) (M K n)).toSheafOfModules :=
  TauCeti.SheafOfModules.tensorProductIso (Y K).sheaf ((J K)^t).sheaf (M K n) ≪≫
    originalCobleOld_exceptionalPower_tensor_pulledTwist_iso K n t

end EPIPaperISexticProj.E0AlgebraicSpecialization
