import EPIEllipticMarkedCubicDiscriminantControlsPeriod

/-! If the discriminant has order two, the Tate parameter also has order two and the change to the original cubic is integral and fixes every special coordinate. -/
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

def OrderTwo (z : PowerSeries K) : Prop := ∃ r : PSˣ, z = X^2 * r.val

theorem OrderTwo.norm {z : PS} (h : OrderTwo z) :
    ‖includePS K z‖ = ‖(parameter K).val‖^2 := by
  obtain ⟨r,e⟩ := h
  have k : ‖includePS K r.val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr (v_point r)
  rw [e,map_mul,map_pow,norm_mul,k,mul_one,norm_pow]
  rfl

theorem comparison_over_disc [CharZero K] (h : AtNode W) (d : OrderTwo W.Δ) :
    ∃ (q : Lˣ) (hq : ‖(q:L)‖ < 1) (c : VariableChange PS),
      ‖(q:L)‖ = ‖(parameter K).val‖^2 ∧ Anchored c ∧
        c.map (includePS K) • tateCurveAt q hq = W.map (includePS K) := by
  have a : 0 < ‖includePS K W.Δ‖ := by
    rw [d.norm];exact pow_pos (norm_pos_iff.mpr (parameter K).ne_zero) _
  have b : ‖includePS K W.Δ‖ < 1 := by
    rw [d.norm];exact pow_lt_one₀ (norm_nonneg _)
      (Valued.toNormedField.norm_lt_one_iff.mpr (v_parameter K)) (by decide : 2 ≠ 0)
  obtain ⟨q,v,l,u⟩ := recover_period W h a b
  obtain ⟨B,t,e⟩ := integral_tate v
  have j : B.c₄^3 * W.Δ = W.c₄^3 * B.Δ := by
    apply (show Function.Injective (includePS K) from IsFractionRing.injective _ _)
    rw [map_mul,map_pow,map_mul,map_pow,← map_c₄,← B.map_Δ,e]
    exact u
  obtain ⟨c,m,y⟩ := anchored_change B W t h j
  refine ⟨q,v,c,l.trans d.norm,m,?_⟩
  rw [← e,map_variableChange,y]

end
end EPI.Elliptic.MarkedCubic
