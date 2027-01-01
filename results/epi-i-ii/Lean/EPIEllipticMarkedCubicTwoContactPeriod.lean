import EPIEllipticMarkedCubicTwoContactCoefficient

/-! An exact order-two Tate period with explicit nonzero leading coefficient, plus a single integral change inducing the identity on the entire special equation. -/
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
variable {R : Type*} [CommRing R] [IsDomain R] {W}

theorem BridgeChart.period [CharZero K] (b : BridgeChart W R) (h : AtNode W) :
    ∃ (q : Lˣ) (hq : ‖(q:L)‖ < 1) (c : VariableChange PS) (v : PSˣ),
      ‖(q:L)‖ = ‖(parameter K).val‖^2 ∧ Anchored c ∧
      c.map (includePS K) • tateCurveAt q hq = W.map (includePS K) ∧
      (q:L) = includePS K (X^2 * v.val) ∧ constantCoeff v.val = quadratic_term W := by
  obtain ⟨q,r,c,x,y,z⟩ := comparison_over_disc W h (b.order h)
  obtain ⟨v,e,k⟩ := b.discriminant h
  obtain ⟨w,a,l⟩ := leading_period r W c y z
  refine ⟨q,r,c,v*w,x,y,z,?_,?_⟩
  · rw [l,e,mul_assoc,Units.val_mul]
  · rw [Units.val_mul,map_mul,k,a,mul_one]

end
end EPI.Elliptic.MarkedCubic
