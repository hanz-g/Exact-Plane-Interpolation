import EPIPaperIRayRoot

/-! A single rationalized formula for the branch through a chosen null point. No division by the square of the direction. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

theorem root_aux {x y z q : ℝ}
    (w : z^2 = y^2-q*x) (h : y+z ≠ 0) :
    x + 2*(-x/(y+z))*y + (-x/(y+z))^2*q = 0 := by
  field_simp
  linear_combination x*w

theorem corrected {u w : V} (e : F.J F.L u ≠ 0) (h : 0 < F.normal u w)
    (d : F.divisor u w ≠ 0) : F.sq (w + F.delta u w • F.L) = 0 := by
  rw [sq_step,F.sym w F.L,delta,divisor]
  refine root_aux ?_ d
  rw [mul_pow,Real.sq_sqrt h.le,normal,mul_div_cancel₀ _ (pow_ne_zero 2 e)]
  rfl

theorem correct_near (h : F.sq u = 0) (e : F.J F.L u ≠ 0) :
    ∀ᶠ w in 𝓝 u, F.sq (w + F.delta u w • F.L) = 0 := by
  have d := (F.smooth_divisor h e).continuousAt.eventually_ne (F.divisor_at h e)
  have g : 0 < F.normal u u := by rw [F.normal_at h e];exact zero_lt_one
  have v := continuousAt_const.eventually_lt (F.smooth_normal u).continuous.continuousAt g
  filter_upwards [d,v] with w a b
  exact F.corrected e b a

theorem unique {x y : ℝ} (a : F.sq (w+x • F.L) = 0) (b : F.sq (w+y • F.L) = 0)
    (c : 2*F.J w F.L + (x+y)*F.sq F.L ≠ 0) : x = y := by
  rw [sq_step] at a b
  have r : (x-y)*(2*F.J w F.L + (x+y)*F.sq F.L) = 0 := by
    linear_combination a - b
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right c)

end Pencil

end
end EPI.RayPair
