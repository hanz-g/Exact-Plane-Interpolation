import EPIEllipticMarkedCubicUnitLabels

/-! Choose the prescribed square root of the crossing label and invert the second label. Both operations respect the residue field. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open PowerSeries Binary
variable {K : Type*} [Field K] [CharZero K]
local notation "PS" => PowerSeries K

omit [CharZero K] in
theorem invert_unit (t : PSˣ) {a : K} (h : constantCoeff t.val = a⁻¹) :
    constantCoeff (↑(t⁻¹) : PS) = a := by
  have k : constantCoeff t.val * constantCoeff (↑(t⁻¹) : PS) = 1 := by
    rw [← map_mul,Units.mul_inv,map_one]
  rw [h] at k
  exact (inv_eq_of_mul_eq_one_right k).symm.trans (inv_inv a)

theorem square_unit (t : PSˣ) {a : K}
    (h : constantCoeff t.val = a^2) :
    ∃ v : PSˣ, constantCoeff v.val = a ∧ v^2 = t := by
  have e : a ≠ 0 := by
    intro l
    apply (t.isUnit.map (constantCoeff (R:=K))).ne_zero
    rw [h,l,zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨v,j,k⟩ := square_series e h
  have u : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (j ▸ e))
  exact ⟨u.unit,j,Units.ext (by rw [Units.val_pow_eq_pow_val,u.unit_spec,k])⟩

end
end EPI.Elliptic.MarkedCubic
