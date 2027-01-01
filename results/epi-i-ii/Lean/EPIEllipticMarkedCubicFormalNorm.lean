import EPIEllipticMarkedCubicTwoContactPeriod

/-! An integral series is bounded and has norm below one precisely when the constant coefficient vanishes. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem integral_bound (z : PS) : ‖includePS K z‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff,LaurentSeries.val_le_one_iff_eq_coe]
  exact ⟨z,rfl⟩

theorem norm_at_node (z : PS) : ‖includePS K z‖ < 1 ↔ constantCoeff z = 0 := by
  constructor
  · intro h
    simpa only [map_zero] using same_start z 0 (by rw [map_zero,sub_zero]; exact h)
  · intro h
    obtain ⟨r,k⟩ := X_dvd_iff.mpr h
    rw [k,map_mul,norm_mul]
    have m : ‖includePS K X‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr (v_parameter K)
    exact (mul_le_of_le_one_right (norm_nonneg _) (integral_bound r)).trans_lt m

theorem norm_of_start {z : PS} (h : constantCoeff z ≠ 0) : ‖includePS K z‖ = 1 :=
  le_antisymm (integral_bound z) (not_lt.mp (fun t => h ((norm_at_node z).mp t)))

end
end EPI.Elliptic.MarkedCubic
