import BiranIIProjectiveCoordinateChartBasis

/-! The target polynomial projective chart has exactly the labelled
normalized coordinates X_j/X_i. This is a target identification,
not a substitution of an abstract model for the original exceptional fibre. -/
namespace BiranII.ProjectiveCoordinateChartBasisFlexible
open HomogeneousLocalization
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u v

variable {σ : Type v} {k : Type (max u v)} [CommRing k] (i : σ)
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "D" => (MvPolynomial {j : σ // j ≠ i} k)
local notation "H" => (Away (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))

def projectiveCoordinateChartBasis : D ≃ₐ[k] H :=
  BiranII.ProjectiveCoordinateChartBasis.projectiveCoordinateChartBasis (k := k) i

theorem actual_projective_coordinate_chart_basis_variable (j : {j : σ // j ≠ i}) :
    projectiveCoordinateChartBasis (k := k) i (MvPolynomial.X j) =
      TauCeti.MvPolynomial.awayXRatio i j.val :=
  BiranII.ProjectiveCoordinateChartBasis.actual_projective_coordinate_chart_basis_variable (k := k) i j

end
end BiranII.ProjectiveCoordinateChartBasisFlexible
