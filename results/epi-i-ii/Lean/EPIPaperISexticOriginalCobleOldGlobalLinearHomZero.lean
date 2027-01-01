import EPIPaperISexticOriginalCobleOldLinearHomSections
import EPIPaperISexticOriginalCobleOldNativeVanishing

/-! Actual original old global sections of the underlying sheaf of local
linear Homs into the genuine named Γ tensor. This does not identify a
separate sheaf-theoretic internal-Hom object or invoke a duality package. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev A (t : ℕ) : (Y K).Modules :=
  ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev L (n : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)
private abbrev T (n : ℤ) : (Y K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (Y K).sheaf
    (originalCobleStrictTransformIdeal K).sheaf (L K n)

/-- All actual compatible sections equal the section represented by the
zero map from the same original exceptional ideal power. -/
@[instance_reducible]
def originalCobleOld_namedSiteTensor_linearHom_globalSections_unique
    (d : ℕ) (hd : d < 6) (t : ℕ) :
    Unique (((A K t).val.linearHom (T K (d : ℤ))).obj.sections) := by
  let e := originalCobleOld_linearHom_namedSiteTensor_sections_equiv K (d : ℤ) t
  let z : OriginalCobleOldVanishingHom K (d : ℤ) t := 0
  refine { default := e.symm z, uniq := fun s => ?_ }
  apply e.injective
  exact (originalCobleOldVanishingHom_eq_zero K d hd t (e s)).trans (e.apply_symm_apply z).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
