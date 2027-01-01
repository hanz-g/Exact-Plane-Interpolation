import EPIPaperICriticalActualRelativeReesChart
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The actual affine Rees arm is proper over the actual DVR polynomial
plane. Its ideal is the same original product of the ten marked ideals.
No projective ambient gluing or cohomological assertion. -/
namespace EPIPaperI.CriticalActualRelativeAffineReesProper

open AlgebraicGeometry
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open scoped BigOperators

set_option autoImplicit false
universe u
variable {k : Type u} [Field k]

theorem original_relative_marked_center_fg (p : Marks k)
    (hp : Function.Injective (centralMarks p)) : (center p).FG := by
  classical
  have markFg (i : Fin 10) : (mark p i).FG :=
    Submodule.fg_span (Set.finite_range (axis p i))
  have prodFg (s : Finset (Fin 10)) : (∏ i ∈ s, mark p i).FG := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top]
      exact Ideal.fg_top _
    | insert i s hi hs =>
      rw [Finset.prod_insert hi]
      exact Ideal.FG.mul (markFg i) hs
  rw [center_product p hp]
  exact prodFg Finset.univ

theorem original_relative_affine_rees_projection_isProper (p : Marks k)
    (hp : Function.Injective (centralMarks p)) : IsProper (projection p) := by
  have hsurj : Function.Surjective
      (algebraMap (Plane k) (reesAlgebra.grade (center p) 0)) := by
    intro x
    obtain ⟨r, hr⟩ := (reesAlgebra.gradeZeroEquiv (center p)).surjective x
    exact ⟨r, (reesAlgebra.gradeZeroEquiv_apply (center p) r).symm.trans hr⟩
  have : Algebra.FiniteType (Plane k) (reesAlgebra (center p)) :=
    reesAlgebra.finiteType_of_fg (original_relative_marked_center_fg p hp)
  have : Algebra.IsIntegral (Plane k) (reesAlgebra.grade (center p) 0) :=
    Algebra.isIntegral_of_surjective hsurj
  change IsProper (Proj.toSpecCoeff (reesAlgebra.grade (center p)))
  infer_instance

end EPIPaperI.CriticalActualRelativeAffineReesProper
