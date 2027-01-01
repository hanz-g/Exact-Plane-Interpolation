import EPIEllipticMarkedCubicPeriodLeadingUnit

/-! On the two-contact chart the coefficient of the Tate period is determined by three low coefficients of the original equation. -/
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
variable {R : Type*} [CommRing R] [IsDomain R] {W}

def quadratic_term (W : WeierstrassCurve (PowerSeries K)) : K :=
  coeff 1 W.a₄ ^ 2 + coeff 1 W.a₃ * coeff 1 W.a₄ - coeff 2 W.a₆

theorem BridgeChart.discriminant (c : BridgeChart W R) (h : AtNode W) :
    ∃ v : PSˣ, W.Δ = X^2*v.val ∧ constantCoeff v.val = quadratic_term W := by
  obtain ⟨_,_,⟨a,ha⟩,⟨b,hb⟩,_⟩ := AtNode.vanishing W h
  obtain ⟨d,hd⟩ := bridge_constant W c.φ c.prime c.reduced c.base c.x c.y c.eqn ha hb
  obtain ⟨s,p,e⟩ := leading_delta W h a b d ha hb hd
  obtain ⟨v,t⟩ := c.order h
  have l : s = v.val := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (p.symm.trans t)
  refine ⟨v,t,?_⟩
  rw [← l,e,quadratic_term,ha,hb,hd,coeff_succ_X_mul 0,coeff_succ_X_mul 0,
    sq X,mul_assoc,coeff_succ_X_mul 1,coeff_succ_X_mul 0]
  simp only [coeff_zero_eq_constantCoeff_apply]

end
end EPI.Elliptic.MarkedCubic
