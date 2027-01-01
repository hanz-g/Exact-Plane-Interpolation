import EPIEllipticMarkedCubicBridgeChart

/-! The formal product for the Tate discriminant supplies a power series multiplier with residue one after evaluation at q. -/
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

theorem tate_leading_unit :
    ∃ v : PSˣ, constantCoeff v.val = 1 ∧
      (tateCurveAt q hq).Δ = (q : L) * includePS K v.val := by
  obtain ⟨a,h,_,e⟩ := exists_tateCurve_Δ_eq_X_mul
  have l := norm_evalIntSeries_le_of_constantCoeff_eq_zero (q:L) hq
    (f:=a-1) (by rw [map_sub,h,map_one,sub_self])
  rw [map_sub,map_one] at l
  obtain ⟨x,t,n⟩ := lift_small (l.trans_lt hq)
  have r : constantCoeff (x+1) = 1 := by rw [map_add,n,map_one,zero_add]
  have v := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (x+1)) from by rw [r];exact isUnit_one)
  refine ⟨v.unit,r,?_⟩
  rw [v.unit_spec,map_add,map_one,t,sub_add_cancel,tateCurveAt_Δ,e,map_mul,evalIntSeries_X]

end
end EPI.Elliptic.MarkedCubic
