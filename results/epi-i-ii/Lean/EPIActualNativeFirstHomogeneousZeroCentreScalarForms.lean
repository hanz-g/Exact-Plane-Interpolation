import EPIActualNativeProjectiveNormalizedPointIdeal
import EPIActualPolynomialProjectiveBaseChange
import EPIActualNativeHomogeneousCenterProductOverlap

/-! Fixed homogeneous forms of the first zero centre and their actual
point-form scalar-chart read. The parameter ideal is a separate consumer. -/
namespace EPI.ActualNativeFirstHomogeneousZeroCentre
open AlgebraicGeometry HomogeneousLocalization MvPolynomial
open EPI.ActualNativeProjectiveNormalizedPointIdeal
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualNativeHomogeneousCenterProductOverlap
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} {k : Type (max u w)} [Field k]
variable (a : σ → k) (l b : σ)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "Gₜ" => (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
local notation "H" => (Away G (MvPolynomial.X b))
local notation "Hₜ" => (Away Gₜ (MvPolynomial.X b))
local notation "f" => (nativePolynomialProjectiveScalarGradedMap σ k (Polynomial k))

private theorem scalar_coordinate_X (j : σ) :
    f (MvPolynomial.X j) = MvPolynomial.X j :=
  MvPolynomial.map_X _ _

private theorem scalar_coordinate_powers_le :
    Submonoid.powers (MvPolynomial.X b : MvPolynomial σ k) ≤
      (Submonoid.powers (MvPolynomial.X b : MvPolynomial σ (Polynomial k))).comap f := by
  rintro _ ⟨n,rfl⟩
  exact ⟨n, by rw [map_pow, scalar_coordinate_X]⟩

/-- The actual degree-zero localization of the fixed scalar graded map. -/
def nativeFirstZeroCentreScalarChartMap : H →+* Hₜ :=
  HomogeneousLocalization.map f (scalar_coordinate_powers_le (k := k) b)

/-- Fixed homogeneous equations, independent of the standard chart. -/
def nativeFirstZeroCentreForms : Set (MvPolynomial σ (Polynomial k)) :=
  Set.range (fun j => f (nativePointLinearForm a l j)) ∪
    Set.range (fun j => MvPolynomial.C (Polynomial.X : (Polynomial k)) * MvPolynomial.X j)

theorem native_first_zero_centre_forms_degree_one {p : MvPolynomial σ (Polynomial k)}
    (hp : p ∈ nativeFirstZeroCentreForms a l) : p ∈ Gₜ 1 := by
  rcases hp with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact GradedRingHom.map_mem f (native_point_linear_form_degree_one a l j)
  · change MvPolynomial.C (Polynomial.X : (Polynomial k)) * MvPolynomial.X j ∈ Gₜ 1
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (Gₜ 1).smul_mem _
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (Polynomial k) j))

theorem native_first_zero_centre_forms_finite [Finite σ] :
    (nativeFirstZeroCentreForms a l).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem native_first_zero_centre_scalar_point_form_chart (j : σ) :
    nativeFirstZeroCentreScalarChartMap (k := k) b
        (nativePointLinearFormChart a l b j) =
      nativeCenterChartEval (Polynomial k) b (f (nativePointLinearForm a l j)) := by
  unfold nativeCenterChartEval
  have hp : f (nativePointLinearForm a l j) ∈ Gₜ 1 :=
    GradedRingHom.map_mem f (native_point_linear_form_degree_one a l j)
  rw [native_point_linear_form_chart_fraction,
    ((mem_homogeneousSubmodule _ _).mp hp).aeval_awayXRatio b]
  unfold nativeFirstZeroCentreScalarChartMap HomogeneousLocalization.Away.mk
  rw [HomogeneousLocalization.map_mk]
  apply congrArg (HomogeneousLocalization.mk :
    HomogeneousLocalization.NumDenSameDeg Gₜ
      (Submonoid.powers (MvPolynomial.X b : MvPolynomial σ (Polynomial k))) → Hₜ)
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · change f ((MvPolynomial.X b : MvPolynomial σ k)^1) =
      (MvPolynomial.X b : MvPolynomial σ (Polynomial k))^1
    rw [map_pow, scalar_coordinate_X]

end
end EPI.ActualNativeFirstHomogeneousZeroCentre
