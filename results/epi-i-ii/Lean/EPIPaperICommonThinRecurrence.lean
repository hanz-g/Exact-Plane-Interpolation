import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! One-sided Diophantine approximation for a cofinal sequence of degrees -/

namespace EPI.Directional
noncomputable section
set_option autoImplicit false

section
/-! One-sided integer approximation without a rational/irrational split -/
/-- If the small error is on the wrong side, use the last multiple before one. -/
theorem close_from_above {x ε : ℝ} (p : 0 < x) (e : 0 < ε) :
    ∃ j d : ℕ, 0 < j ∧ (j:ℝ)*x ≤ d ∧ (d:ℝ) < j*x + ε := by
  obtain ⟨N,a⟩ := exists_nat_gt (1/ε)
  have hN : 0 < N := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1/ε).trans a)
  obtain ⟨j,h,_,b⟩ := Real.exists_nat_abs_mul_sub_round_le x hN
  let d : ℤ := round (j*x)
  have t : |(j:ℝ)*x-d| < ε := b.trans_lt (by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ e).mp a,e])
  have pos : 0 < (j:ℝ)*x := by positivity
  rcases le_or_gt ((j:ℝ)*x) d with c|c
  · have y : 0 ≤ d := by exact_mod_cast (pos.le.trans c)
    refine ⟨j,d.toNat,h,?_⟩
    rw [← Int.cast_natCast d.toNat, Int.toNat_of_nonneg y]
    exact ⟨c,by linarith only [(abs_lt.mp t).1]⟩
  let r : ℝ := j*x-d
  have hr : 0 < r := sub_pos.mpr c
  have he : r < ε := (abs_lt.mp t).2
  let m := ⌊1/r⌋₊
  have y : (m:ℝ)*r ≤ 1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have z : 1 < ((m:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (1/r))
  by_cases g : m = 0
  · refine ⟨j,⌈j*x⌉₊,h,Nat.le_ceil _,?_⟩
    simp only [g,Nat.cast_zero,zero_add,one_mul] at z
    linarith only [z,he,Nat.ceil_lt_add_one pos.le]
  have eq : (↑(m*j):ℝ)*x = (m:ℝ)*d + m*r := by
    unfold r
    push_cast
    ring
  have u : 0 ≤ (m:ℤ)*d+1 := by
    have v : 0 ≤ (m:ℝ)*d+1 := by
      linarith only [y,eq,show 0 ≤ (↑(m*j):ℝ)*x by positivity]
    exact_mod_cast v
  refine ⟨m*j,((m:ℤ)*d+1).toNat,mul_pos (Nat.pos_of_ne_zero g) h,?_⟩
  rw [← Int.cast_natCast ((m:ℤ)*d+1).toNat, Int.toNat_of_nonneg u]
  push_cast
  rw [Nat.cast_mul] at eq
  constructor <;> linarith only [eq,y,z,he]
end

section
/-! Cofinal degrees in a prescribed one-sided strip -/
/-- First dilate enough to make the degree large. Then approximate from above. -/
theorem strip_multiples {R ε : ℝ} (p : 0 < R) (e : 0 < ε) (M : ℕ) :
    ∃ j d : ℕ, 0 < j ∧ M ≤ d ∧ (j:ℝ)*R ≤ d ∧ (d:ℝ) < j*R + ε := by
  obtain ⟨n,a⟩ := exists_nat_gt ((M:ℝ)/R)
  have b : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) a)
  have z := (div_lt_iff₀ p).mp a
  obtain ⟨j,d,h,c,u⟩ := close_from_above (mul_pos (Nat.cast_pos.mpr b) p) e
  have g : (1:ℝ) ≤ j := by exact_mod_cast h
  have y := z.le.trans ((le_mul_of_one_le_left (by positivity) g).trans c)
  refine ⟨j*n,d,mul_pos h b,Nat.cast_le.mp y,?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact ⟨c,u⟩

theorem strip_negative {R S d : ℝ} (a : 100 ≤ d)
    (u : d < R + 0.01) (s : 3.1*R ≤ S) : (d+1)*(d+2) < R^2+S := by
  have k := mul_lt_mul_of_pos_right (show d-R < 0.01 by linarith only [u])
    (show 0 < d+R by linarith only [a,u])
  linarith only [a,u,s,k]
end

end
end EPI.Directional
