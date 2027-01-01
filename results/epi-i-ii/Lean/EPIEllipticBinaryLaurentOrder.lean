import EPIEllipticBinaryGermDimension

/-! Orders of Laurent multiples and powers in the unshifted local coordinate. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem order_integral (u : P₀) : 0 ≤ (includePS K u).order := by
  by_cases a : includePS K u = 0
  · rw [a,HahnSeries.order_zero]
  by_contra! b
  apply HahnSeries.leadingCoeff_ne_zero.mpr a
  rw [HahnSeries.leadingCoeff_eq]
  change (HahnSeries.ofPowerSeries ℤ K u).coeff _ = 0
  rw [PowerSeries.coeff_coe,ite_eq_left b]

theorem order_point (u : P₀ˣ) : (point u).val.order = 0 := by
  have a : (point u).val * (point u⁻¹).val = 1 := by
    change includePS K u.val * includePS K (u⁻¹).val = 1
    rw [← map_mul,Units.mul_inv,map_one]
  have b := HahnSeries.order_mul (point u).ne_zero (point u⁻¹).ne_zero
  rw [a,HahnSeries.order_one] at b
  have x : 0 ≤ (point u).val.order := order_integral u.val
  have y : 0 ≤ (point u⁻¹).val.order := order_integral (u⁻¹).val
  omega

theorem order_power (u : L₀ˣ) (d : ℤ) : (u.val^d).order = d * u.val.order := by
  have next (x : ℤ) : (u.val^(x+1)).order = (u.val^x).order + u.val.order := by
    rw [zpow_add₀ u.ne_zero,zpow_one,HahnSeries.order_mul
      (zpow_ne_zero _ u.ne_zero) u.ne_zero]
  induction d using Int.induction_on with
  | zero => rw [zpow_zero,HahnSeries.order_one,zero_mul]
  | succ i ih => rw [next,ih,add_mul,one_mul]
  | pred i ih =>
    have t := next (-(i:ℤ)-1)
    rw [sub_add_cancel,ih] at t
    rw [sub_mul,one_mul]
    omega

end
end EPI.Elliptic.Binary
