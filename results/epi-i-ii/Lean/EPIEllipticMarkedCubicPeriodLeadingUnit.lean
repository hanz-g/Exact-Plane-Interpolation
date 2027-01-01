import EPIEllipticMarkedCubicTateLeadingUnit

/-! The anchored change preserves the leading coefficient, not only the order, of the discriminant and period. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem leading_period (c : VariableChange PS) (a : Anchored c)
    (e : c.map (includePS K) • tateCurveAt q hq = W.map (includePS K)) :
    ∃ w : PSˣ, constantCoeff w.val = 1 ∧
      (q:L) = includePS K (W.Δ * w.val) := by
  obtain ⟨v,hv,ev⟩ := tate_leading_unit hq
  have f : constantCoeff (↑v⁻¹ : PS) = 1 := invert_unit v (by rw [hv,inv_one])
  refine ⟨c.u^12 * v⁻¹,?_,?_⟩
  · rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,a.scale,f,one_pow,mul_one]
  rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_mul,map_pow,← map_Δ,← e,variableChange_Δ,ev]
  change _ = includePS K (↑c.u⁻¹:PS)^12 * _ * _
  rw [← mul_assoc, mul_comm (includePS K (↑c.u⁻¹:PS)^12),mul_assoc _ (includePS K (↑c.u⁻¹:PS)^12),
    ← mul_pow,← map_mul,Units.inv_mul,map_one,one_pow,mul_one,mul_assoc,
    ← map_mul,Units.mul_inv,map_one,mul_one]

end
end EPI.Elliptic.MarkedCubic
