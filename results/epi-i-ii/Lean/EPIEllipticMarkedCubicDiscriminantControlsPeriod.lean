import EPIEllipticMarkedCubicIntegralTate

/-! The absolute value of the Tate parameter equals the absolute value of the discriminant for a nodal integral model. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "L" => LaurentSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem c₄_unit_norm (h : AtNode W) : ‖includePS K W.c₄‖ = 1 := by
  have a := (AtNode.coeffs W h).2.2.2.1
  have v := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff W.c₄) from by rw [a]; exact isUnit_one)
  exact Valued.toNormedField.norm_eq_one_iff.mpr (v_point v.unit)

theorem recover_period (h : AtNode W)
    (w : 0 < ‖includePS K W.Δ‖) (z : ‖includePS K W.Δ‖ < 1) :
    ∃ (q : Lˣ) (hq : ‖(q : L)‖ < 1), ‖(q:L)‖ = ‖includePS K W.Δ‖ ∧
      (tateCurveAt q hq).c₄^3 * includePS K W.Δ =
        includePS K W.c₄ ^ 3 * (tateCurveAt q hq).Δ := by
  let D := W.map (includePS K)
  have e : D.Δ = includePS K W.Δ := W.map_Δ _
  have r : D.c₄ = includePS K W.c₄ := W.map_c₄ _
  have d : D.Δ ≠ 0 := by rw [e];exact norm_pos_iff.mp w
  let _ : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr d⟩
  have j : ‖D.j‖ = ‖includePS K W.Δ‖⁻¹ := by
    rw [j_eq,norm_mul,norm_inv,norm_pow,r,c₄_unit_norm W h,one_pow,mul_one,e]
  have k : 1 < ‖D.j‖ := by rw [j];exact one_lt_inv₀ w |>.mpr z
  let q := tateParameterOfJ D.j k
  let hq := norm_tateParameterOfJ_lt_one D.j k
  refine ⟨q,hq,by rw [norm_tateParameterOfJ,j,inv_inv],?_⟩
  have a : (tateCurveAt q hq).j = D.j := j_tateCurveAt_tateParameterOfJ D.j k
  rw [j_eq,j_eq,← div_eq_inv_mul,← div_eq_inv_mul] at a
  rw [← r,← e]
  exact (div_eq_div_iff (tateCurveAt q hq).isUnit_Δ.ne_zero d).mp a

end
end EPI.Elliptic.MarkedCubic
