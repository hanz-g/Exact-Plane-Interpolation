import EPIActualPositiveProjTwistingAdjoint
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Specialize the already proven generic official Proj comparison to the
actual original coefficient cut, with precisely the original positive twist. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
local notation "G" => originalCobleDVRPlaneGrading K
local notation "H" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "p" => originalCobleDVRPlaneGradedCut K
local notation "f" => originalCobleDVRPlaneCut K

private theorem actual_relative_plane_standard_degree_one_cover :
    (⨆ i : Fin 3, Proj.basicOpen G (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top G MvPolynomial.X
    (MvPolynomial.irrelevant_eq_span_X (Fin 3) (PowerSeries K)).le

theorem originalCobleDVRPlaneTwistingCut_positive_isIso (n : ℕ) :
    IsIso (originalCobleDVRPlaneTwistingCut K (n : ℤ)) := by
  let Y : Fin 3 → MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X
  have hY (i : Fin 3) : Y i ∈ G 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
  exact Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover p
    (EPIPaperISexticProj.E0AlgebraicSpecialization.originalCut_irrelevant K) n Y hY (actual_relative_plane_standard_degree_one_cover K)

/-- Pullback of actual O(d) along the coefficient cut, for the original
nonnegative interpolation degrees. Its hom is the actual adjoint. -/
def originalCobleDVRPlaneTwistingCut_positive_iso (n : ℕ) :
    (pullback f).obj (Proj.twistingSheaf G (n : ℤ)) ≅ Proj.twistingSheaf H (n : ℤ) :=
  let _ : IsIso (originalCobleDVRPlaneTwistingCut K (n : ℤ)) :=
    originalCobleDVRPlaneTwistingCut_positive_isIso K n
  asIso (originalCobleDVRPlaneTwistingCut K (n : ℤ))

end EPIPaperISexticProj.E0AlgebraicSpecialization
