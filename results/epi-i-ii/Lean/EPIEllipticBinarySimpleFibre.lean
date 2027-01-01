import EPIEllipticBinaryEquality

/-! The two primitive functions provide a nonsingular chart at every integral trace, with the even coordinate a unit. -/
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


theorem even_unit (p : 0 < t) (ξ : P₀) :
    constantCoeff (theta ξ t 0) ≠ 0 := by
  rw [theta,onFibre,← coeff_zero_eq_constantCoeff,coeff_map]
  apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
  intro h
  have a := congrArg (coeff 0) (first p ξ)
  rw [coeff_map,h,map_zero,coeff_one,ite_eq_left rfl] at a
  exact zero_ne_one a

theorem wedge (p : 0 < t) (ξ : P₀) :
    constantCoeff (theta ξ t 0) * coeff 1 (theta ξ t 1) -
    constantCoeff (theta ξ t 1) * coeff 1 (theta ξ t 0) ≠ 0 := by
  have h := (fibre_unit p ξ 1).ne_zero
  rw [Matrix.det_fin_two] at h
  have a : basisTerm ξ t (0 : Fin 2) = theta ξ t 0 := by
    change _ ^ 1 * _ ^ 0 = _
    rw [pow_zero,pow_one,mul_one]
  have b : basisTerm ξ t (1 : Fin 2) = theta ξ t 1 := by
    change _ ^ 0 * _ ^ 1 = _
    rw [pow_zero,pow_one,one_mul]
  simpa only [fibreMatrix,Matrix.of_apply,a,b,Fin.val_zero,Fin.val_one,
    coeff_zero_eq_constantCoeff] using h

end
end EPI.Elliptic.Binary
