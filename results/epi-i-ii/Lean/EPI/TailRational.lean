import EPI.TailWindow

/-! A rational in the required one-sided interval with reduced denominator greater than b. Use the next grid point of denominator b!. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b j : ℤ} {z : ℝ}

theorem large_denominator {x y : ℝ} (h : x < y) (b : ℕ) :
    ∃ q : ℚ, x < q ∧ (q:ℝ) < y ∧ b < q.den := by
  let F := b.factorial
  have a : (0:ℝ)<F := by exact_mod_cast Nat.factorial_pos b
  have t : x < (⌊x*F⌋+1:ℝ)/F :=
    (lt_div_iff₀ a).mpr (Int.lt_floor_add_one _)
  obtain ⟨q,u,v⟩ := exists_rat_btwn (lt_min h t)
  obtain ⟨v,w⟩ := lt_min_iff.mp v
  refine ⟨q,u,v,?_⟩
  by_contra! z
  obtain ⟨n,d⟩ := Nat.dvd_factorial q.den_pos z
  have r : (q:ℝ)*F = ((q.num*n:ℤ):ℝ) := by
    have e : (q.den:ℝ)*q = q.num := by exact_mod_cast q.den_mul_eq_num
    rw [show F = _ from d]
    push_cast
    rw [← e]
    ring
  have j := (Int.floor_le (x*F)).trans_lt (mul_lt_mul_of_pos_right u a)
  rw [lt_div_iff₀ a,r] at w
  rw [r] at j
  have g : ⌊x*F⌋ < q.num*n := by exact_mod_cast j
  have k : q.num*n < ⌊x*F⌋ + 1 := by exact_mod_cast w
  omega

def idealRate (d m a b : ℤ) (L : ℝ) :=
  (9 + 2*((e d m:ℝ) - target d m a b L)/((a:ℝ)-1)) / (τ a b)^2

def chosen (d m a b : ℤ) (L z : ℝ) :=
  idealRate d m a b L < z ∧ z < idealRate d m a b L + 0.000000001 / a

theorem choose_speed (d m b : ℤ) (L : ℝ) (h : 0 < a) :
    ∃ z : ℚ, chosen d m a b L z ∧ b.toNat < z.den := by
  have u : (0:ℝ)<a := by exact_mod_cast h
  obtain ⟨z,i,j,t⟩ := large_denominator (show idealRate d m a b L <
    idealRate d m a b L + 0.000000001 / a from lt_add_of_pos_right _ (by positivity)) b.toNat
  exact ⟨z,⟨i,j⟩,t⟩

end
end EPI.Tail
