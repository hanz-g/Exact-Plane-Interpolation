import EPI.MiddleValues

/-! Opposite strict poles contribute exactly minus one. The two long-end floors cancel in the reflected sum after the unit correction. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

variable {r : Row} {i : ℕ}

theorem opposite {x : ℝ} {j k : ℤ} (a : Strict x j) (b : Strict (-x) k) : j+k = -1 := by
  have s : (j:ℝ)+k < 0 := by linarith only [a.1,b.1]
  have t : (-2:ℝ) < (j:ℝ)+k := by linarith only [a.2,b.2]
  have h : j+k < 0 := by exact_mod_cast s
  have l : -2 < j+k := by exact_mod_cast t
  omega

theorem swaps (u : Ready r) (w : i < r.a) (d : ℤ) :
    long r i d + long r (r.n-i) (-d) = -1 := by
  have e := long_strict u u.radius_pos le_rfl w d
  have v : r.n-i < r.a := by unfold Row.n; omega
  have f := long_strict u u.radius_pos le_rfl v (-d)
  rw [reverse_j w] at f
  push_cast at f
  apply opposite e
  convert f using 1
  ring

theorem antisymmetric (u : Ready r) (w : i < r.a) : cut r (r.n-i) = -cut r i := by
  have a := swaps u w r.den
  have b := swaps u w (-r.den)
  rw [neg_neg] at b
  have := long_pair u i
  have := long_pair u (r.n-i)
  omega

theorem cancel (u : Ready r) : ∑ i ∈ range r.a, cut r i = 0 := by
  have g := sum_range_reflect (cut r) r.a
  have h : ∑ i ∈ range r.a, cut r (r.a-1-i) = ∑ i ∈ range r.a, -cut r i :=
    sum_congr rfl fun _ t => antisymmetric u (mem_range.mp t)
  rw [g,sum_neg_distrib] at h
  omega

end One

end
end EPI.Tail.Middle
