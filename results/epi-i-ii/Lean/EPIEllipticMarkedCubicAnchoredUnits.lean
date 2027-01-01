import EPIEllipticMarkedCubicIntegralChange
import EPIEllipticMarkedCubicTwoUnits

/-! Lift the fourth root with prescribed constant coefficient one. No closure of the residue field or of the fraction field is needed. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => PowerSeries K

theorem anchored_fourth_root {x y : P} {a : K} (ha : a ≠ 0)
    (hx : constantCoeff x = a) (hy : constantCoeff y = a) :
    ∃ u : Pˣ, constantCoeff u.val = 1 ∧ x = u.val^4 * y := by
  have sx := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff x) from isUnit_iff_ne_zero.mpr (by rwa [hx]))
  have sy := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff y) from isUnit_iff_ne_zero.mpr (by rwa [hy]))
  let v := sx.unit / sy.unit
  have k : v.val * y = x := by
    change v.val * sy.unit.val = sx.unit.val
    rw [← Units.val_mul];simp only [v,div_mul_cancel]
  have e : constantCoeff v.val = (1:K)^2 := by
    have t := congrArg constantCoeff k
    rw [map_mul,hx,hy] at t
    apply mul_right_cancel₀ ha
    rw [t,one_pow,one_mul]
  obtain ⟨b,hb,fb⟩ := square_unit v e
  obtain ⟨u,j,n⟩ := square_unit b (a:=1) (by rwa [one_pow])
  refine ⟨u,j,?_⟩
  have p : u^4 = v := by rw [show 4 = 2*2 from rfl,pow_mul,n,fb]
  rwa [← Units.val_pow_eq_pow_val,p,eq_comm]

end
end EPI.Elliptic.MarkedCubic
