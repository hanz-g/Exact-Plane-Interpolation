import EPIEllipticMarkedCubicFormalNorm

/-! A homogeneous ratio with nonvanishing denominator reads the mark on the nodal component even when the affine coordinates have poles. -/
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

theorem ratio_residue {s t : PS} (a : K) (h : constantCoeff t ≠ 0)
    (hs : constantCoeff s = a * constantCoeff t) :
    ‖includePS K s / includePS K t - includePS K (C a)‖ < 1 := by
  have w := norm_of_start h
  have v : includePS K t ≠ 0 := norm_ne_zero_iff.mp (by rw [w];exact one_ne_zero)
  rw [div_sub' v,norm_div,w,div_one,← map_mul,← map_sub,norm_at_node]
  rw [map_sub,map_mul,constantCoeff_C,hs,mul_comm a,sub_self]

theorem tate_large {x y : L} (h : (tateCurveAt q hq).toAffine.Equation x y)
    (z : 1 ≤ ‖x+y‖) : 1 ≤ ‖x‖ := by
  by_contra! n
  have m := norm_lt_one_of_equation ((norm_tateCurveA₄_le (q:L) hq).trans hq.le)
    ((norm_tateCurveA₆ (q:L) hq).trans_lt hq) n ((tateCurveAt_equation_iff q hq).mp h)
  exact (not_lt.mpr z) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt n m))

end
end EPI.Elliptic.MarkedCubic
