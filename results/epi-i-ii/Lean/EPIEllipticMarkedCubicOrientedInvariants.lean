import EPIEllipticMarkedCubicAnchoredUnits

/-! Both weights follow from the fourth root reducing to one. The sixth weight has only one sign compatible with a nodal special fiber. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => PowerSeries K
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem oriented_invariants
    (a : constantCoeff W.c₄ = 1) (a' : constantCoeff W'.c₄ = 1)
    (b : constantCoeff W.c₆ = -1) (b' : constantCoeff W'.c₆ = -1)
    (j : W.c₄^3 * W'.Δ = W'.c₄^3 * W.Δ) :
    ∃ u : Pˣ, constantCoeff u.val = 1 ∧ W.c₄ = u.val^4*W'.c₄ ∧ W.c₆ = u.val^6*W'.c₆ := by
  obtain ⟨u,h,l⟩ := anchored_fourth_root one_ne_zero a a'
  have hk : W'.c₄ ≠ 0 := fun z => by simp [z] at a'
  have d : W.Δ = u.val^12 * W'.Δ := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hk)
    rw [← j,l,mul_pow,← pow_mul]
    ring
  have e : W.c₆^2 = (u.val^6 * W'.c₆)^2 := by
    have m := W.c_relation
    rw [l,d] at m
    linear_combination m - u.val^12 * W'.c_relation
  refine ⟨u,h,l,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with p|p
  · exact p
  have f := congrArg constantCoeff p
  rw [map_neg,map_mul,map_pow,h,one_pow,one_mul,b,b',neg_neg] at f
  norm_num at f

end
end EPI.Elliptic.MarkedCubic
