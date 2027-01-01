import EPIEllipticMarkedCubicIntegralUnits

/-! A prescribed reduction of y/(x+y) gives the leading coefficient of a single Tate unit lifting the marked point. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
variable {q p : (LaurentSeries K)ˣ} {x y : LaurentSeries K} (hq : ‖(q:LaurentSeries K)‖ < 1)

include hq in
theorem read_nodal (h : (tateCurveAt q hq).toAffine.Equation x y) (hx : 1 ≤ ‖x‖)
    (a : K) (h₀ : ‖y/(x+y) - includePS K (C a)‖ < 1) :
    ∃ w : PSˣ, constantCoeff w.val = a ∧ point w ∉ Subgroup.zpowers q ∧
      tateUniformizationX q (point w) = x ∧ tateUniformizationY q (point w) = y := by
  obtain ⟨_,u,k,b,r,t,l⟩ := nodal_lift hq h hx
  obtain ⟨w,rfl⟩ := lift_unit u k
  refine ⟨w,?_,b,r,t⟩
  refine (same_start w.val (C a) ?_).trans (constantCoeff_C a)
  have e := (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt h₀ (l.trans_lt hq))
  rwa [sub_sub_sub_cancel_left] at e

end
end EPI.Elliptic.MarkedCubic
