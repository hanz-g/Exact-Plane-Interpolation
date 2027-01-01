import EPI.RotationBalance
import EPI.MiddleQuota

/-! Recover the precise nested quotient lengths from a positive reduced rational speed, including the truncation beyond the final marking. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Tail.Middle

variable {d m : ℤ} {a b p q : ℕ} {z : ℚ}

theorem reduced_speed (h : 0 < (z:ℝ)) : speed z.num.natAbs z.den = z := by
  have w := (Rat.num_pos.mpr (show 0 < z by exact_mod_cast h)).le
  rw [speed,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg w,Rat.num_div_den]

theorem reduced_admissible (h : Parameters d m a b z) :
    admissible a b z.num.natAbs z.den := by
  have i : 2 ≤ a := by exact_mod_cast h.fastPow
  have j : 2 ∣ a := by exact_mod_cast h.even
  have k : 2 ≤ b := by exact_mod_cast h.slowPow
  have w : b < z.den := by simpa using h.den
  have v : 0 < (z.den:ℝ) := by have := z.den_pos; positivity
  have u := h.range
  have g := h.interior
  have t := reduced_speed (show 0 < (z:ℝ) by linarith only [u.1])
  rw [← t,cast_speed] at u g
  rw [lt_div_iff₀ v,div_lt_iff₀ v] at u
  rw [div_mul_eq_mul_div,lt_div_iff₀ v,div_lt_iff₀ v] at g
  push_cast at g
  refine ⟨i,j,k,w,z.reduced,?_,?_,?_,?_⟩
  · exact_mod_cast (show (z.den:ℝ) < 3*z.num.natAbs by linarith only [u.1])
  · exact_mod_cast (show 2*(z.num.natAbs:ℝ) < z.den by linarith only [u.2])
  · exact_mod_cast (show (a:ℝ)*z.den < 2*z.num.natAbs*(b:ℝ) by linarith only [g.1])
  have y : 2*(z.num.natAbs:ℝ)*b < 2*((a:ℝ)-1)*z.den := by linarith only [g.2]
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ a)] at y
  exact_mod_cast y

theorem Family.quota_sum {r : Family} (h : admissible r.a r.b p q)
    (t : r.T = 1/(speed p q:ℝ)) :
    ∑ i ∈ range r.a, (r.q i:ℤ) = floorSum r.b (speed p q) := by
  have v : 0 < q := by have := h.2.2.2.1; omega
  rw [sum_exact v,evaluate_eq v,← One.lattice h,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Family.q,t,cast_speed,one_div_div,div_mul_eq_mul_div,
    show (q:ℝ)*(i+1) = ((q*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]

end
end EPI.Moment.Rotation
