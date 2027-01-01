import EPIPaperISexticOriginalCobleOldPulledTwistNamedSiteTensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import Mathlib.CategoryTheory.HomCongr

/-! Global sections of the actual linear-Hom sheaf of sets on the same
old surface. This realizes the native Hom, independently of any global
invertibility or monoidal-closed instance. It does not assert vanishing. -/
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
private abbrev A (t : ℕ) : (Y K).Modules :=
  ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev M (n : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)
private abbrev I := originalCobleStrictTransformIdeal K
private abbrev B (n : ℤ) : (Y K).Modules :=
  (idealTimesModule (I K) (M K n)).toSheafOfModules
private abbrev T (n : ℤ) : (Y K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (Y K).sheaf (I K).sheaf (M K n)

/-- Direct native correspondence: the source is the set of actual
compatible local linear Hom sections on the original old surface. -/
def originalCobleOld_linearHom_sections_equiv (n : ℤ) (t : ℕ) :
    ((A K t).val.linearHom (B K n)).obj.sections ≃ (A K t ⟶ B K n) :=
  SheafOfModules.linearHomSectionsEquiv (A K t) (B K n)

/-- The same global sections, using the verified literal named site tensor
in the target, with the same exceptional power in the source. -/
def originalCobleOld_linearHom_namedSiteTensor_sections_equiv (n : ℤ) (t : ℕ) :
    ((A K t).val.linearHom (T K n)).obj.sections ≃ (A K t ⟶ B K n) :=
  (SheafOfModules.linearHomSectionsEquiv (A K t) (T K n)).trans
    ((Iso.refl (A K t)).homCongr (originalCobleOld_strictTransform_named_site_tensor_iso K n))

end EPIPaperISexticProj.E0AlgebraicSpecialization
