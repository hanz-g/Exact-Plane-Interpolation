import EPIPaperICriticalProjectiveX0WeightFrame
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Properness of the actual original polynomial Proj over its
coefficient ring. The degree-zero component really is the named
coefficient ring; no normality, characteristic, or reducedness condition. -/
namespace EPIPaperI.CriticalOriginalProjectivePlaneProper

open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_projective_degree_zero_surjective :
    Function.Surjective (algebraMap R (planeGrading R 0)) := by
  intro x
  have hmem : x.val ∈ (1 : Submodule R (MvPolynomial (Fin 3) R)) :=
    (MvPolynomial.homogeneousSubmodule_zero (σ := Fin 3) (R := R)) ▸ x.property
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hmem
  refine ⟨r, Subtype.ext ?_⟩
  exact (SetLike.GradeZero.coe_algebraMap (planeGrading R) r).trans hr

theorem original_projective_plane_to_coefficient_isProper :
    IsProper (Proj.toSpecCoeff (R := R) (planeGrading R)) := by
  have : Algebra.IsIntegral R (planeGrading R 0) :=
    Algebra.isIntegral_of_surjective (original_projective_degree_zero_surjective R)
  infer_instance

end
end EPIPaperI.CriticalOriginalProjectivePlaneProper
