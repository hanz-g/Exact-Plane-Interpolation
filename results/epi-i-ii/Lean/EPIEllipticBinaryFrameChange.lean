import EPIEllipticBinaryFrameLift

/-! Only the constant terms are tested. The whole affine chart is then admissible for every truncated staircase. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}


theorem Adapted.change (a : Adapted r u v ξ t) (p : 0 < t) (n : ℕ) :
    LocalChange (frameScale r ξ t n) (relative u v ξ t) := by
  constructor
  · rw [relative,map_add,map_mul,constantCoeff_C,constantCoeff_C,map_add,map_mul,lift_constant]
    exact a.zero
  · rw [relative,map_add,coeff_C_mul,lift_coeff,coeff_C,ite_eq_right (by decide),
      zero_add,map_mul,constantCoeff_C]
    exact mul_ne_zero a.direction
      ((map_ne_zero_iff _ (algebraMap L₀ S).injective).mpr (ratio_tangent p ξ))
  rw [frameScale,map_mul,constantCoeff_C,map_pow,map_mul,map_pow,lift_constant]
  exact mul_ne_zero a.line (pow_ne_zero _
    ((map_ne_zero_iff _ (algebraMap L₀ S).injective).mpr (even_unit p ξ)))

theorem standard (S : Type*) [Field S] [Algebra (LaurentSeries K) S]
    (p : 0 < t) (ξ : P₀) :
    Adapted (1 : PowerSeries S)
      (-C (algebraMap L₀ S (constantCoeff (theta ξ t 1))))
      (C (algebraMap L₀ S (constantCoeff (theta ξ t 0)))) ξ t := by
  constructor
  · simp
  · rw [constantCoeff_C]
    exact (map_ne_zero_iff _ (algebraMap L₀ S).injective).mpr (even_unit p ξ)
  rw [map_neg,constantCoeff_C,constantCoeff_C,← map_mul,← map_mul,even_ratio p,
    neg_add_cancel]

end
end EPI.Elliptic.Binary
