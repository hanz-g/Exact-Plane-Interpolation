import EPI.TailBounds

/-! The open strip implies (11.1), the scale bounds and the affine location of both integer candidates. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def η (d m : ℤ) : ℝ := d - r*m
def scale (m : ℤ) : ℝ := ell0*m
def center (d m : ℤ) : ℝ := (χ d m : ℝ)/scale m

def small (d m : ℤ) := (1+(η d m ^ 2 + 3*η d m)/2) / scale m

variable {d m : ℤ}

theorem η_bounds (h : Strip d m) : 0 < η d m ∧ η d m < r-3 := by
  obtain ⟨g,t,x,y⟩ := h
  have j : (0:ℝ) ≤ d := by exact_mod_cast g
  have i : (0:ℝ) < m := by exact_mod_cast t
  have w : 0 < r := by linarith [root_bounds]
  have l : (r*m)^2 < (d:ℝ)^2 := by rw [mul_pow,square]; exact_mod_cast x
  have u : ((d:ℝ)+3)^2 < (r*((m:ℝ)+1))^2 := by rw [mul_pow,square]; exact_mod_cast y
  rw [η]
  have a := (sq_lt_sq₀ (by positivity) j).mp l
  have b := (sq_lt_sq₀ (by positivity) (by positivity)).mp u
  constructor <;> linarith

theorem integer_step (h : Strip d m) : d = ⌊r*m⌋+1 := by
  have a := η_bounds h
  unfold η at a
  have l : d-1 ≤ ⌊r*m⌋ := Int.le_floor.mpr (by push_cast;linarith [root_bounds])
  have u : ⌊r*m⌋ < d := by
    by_contra! t
    have b := Int.le_floor.mp t
    linarith
  omega

theorem scale_bound (h : 60000 ≤ m) :
    539 < scale m ∧ (200000 ≤ m → 1798 < scale m) := by
  have t : (60000:ℝ) ≤ m := by exact_mod_cast h
  have e := mul_lt_mul_of_pos_right base_bounds.1 (show (0:ℝ) < m by linarith)
  unfold scale
  refine ⟨by linarith,fun a => ?_⟩
  have j : (200000:ℝ) ≤ m := by exact_mod_cast a
  linarith

theorem small_bounds (h : Strip d m) (g : 60000 ≤ m) : 0 ≤ small d m ∧ small d m ≤ 0.003 := by
  have a := (scale_bound g).1
  have b := η_bounds h
  have n : 0 < scale m := by linarith
  have p : 0 < η d m := b.1
  have y : η d m < 0.16228 := by linarith [root_bounds]
  rw [small,div_le_iff₀ n]
  exact ⟨by positivity,by nlinarith⟩

theorem expansion (d m : ℤ) :
    (χ d m:ℝ) = (r*η d m-(10-3*r)/2)*m + (1+(η d m ^ 2+3*η d m)/2) := by
  have a : 2*(χ d m:ℝ) = ((d:ℝ)+1)*(d+2) - 10*m*((m:ℝ)+1) := by
    exact_mod_cast section_double d m
  unfold η
  linear_combination a/2 + ((m:ℝ)^2/2)*square

theorem locate (g : 60000 ≤ m) :
    center d m = M * η d m - N + small d m := by
  have j : scale m ≠ 0 := by linarith [(scale_bound g).1]
  unfold center small
  rw [expansion,add_div]
  congr 1
  rw [div_eq_iff j,scale]
  linear_combination -η d m*m*M_eq + (m:ℝ)*N_eq

end
end EPI.Tail
