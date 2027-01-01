import EPIEllipticBinarySimpleFibre

/-! The ratio of the odd and even theta coordinates has nonzero first derivative. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
local notation "L₁" => PowerSeries (LaurentSeries K)


def ratio (ξ : P₀) (t : ℕ) : L₁ := (theta ξ t 0)⁻¹ * theta ξ t 1

theorem even_ratio (p : 0 < t) (ξ : P₀) : theta ξ t 0 * ratio ξ t = theta ξ t 1 := by
  rw [ratio,← mul_assoc,PowerSeries.mul_inv_cancel _ (even_unit p ξ),one_mul]

theorem ratio_tangent (p : 0 < t) (ξ : P₀) : coeff 1 (ratio ξ t) ≠ 0 := by
  intro z
  have a := wedge p ξ
  rw [← even_ratio p ξ,coeff_one_mul,z,zero_mul,add_zero,map_mul] at a
  exact a (by ring)

theorem ratio_origin (p : 0 < t) (ξ : P₀) :
    constantCoeff (ratio ξ t) = constantCoeff (theta ξ t 1) / constantCoeff (theta ξ t 0) := by
  rw [eq_div_iff (even_unit p ξ),mul_comm,← map_mul,even_ratio p]

end
end EPI.Elliptic.Binary
