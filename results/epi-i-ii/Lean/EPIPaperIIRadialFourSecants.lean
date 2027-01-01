import EPI.TailConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Cumulative radial control by four secants. -/

namespace BiranII.RadialCuts
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail (root_bounds)
variable {r d t b e g x y z : ℝ}

section
/-! Correct the next radial cut using the outstanding error, preserving both sides of the step. -/
def adjust (b e x : ℝ) := max (-(b-e/2)) (min x (b-e/2))

theorem adjust_bounds (he : e ≤ b) (ep : 0 ≤ e) :
    |adjust b e x| ≤ b-e/2 := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem correct (he : e ≤ b) (ep : 0 ≤ e)
    (hy : |y-adjust b e x| ≤ e/2) :
    |y| ≤ b ∧ |x-y| ≤ max (e/2) (|x|-(b-e)) := by
  have h := adjust_bounds (x := x) he ep
  rw [abs_le] at hy h
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  by_cases hl : x < -(b-e/2)
  · rw [adjust,max_eq_left ((min_le_left _ _).trans hl.le)] at hy
    rw [abs_of_neg (by linarith : x < 0)]
    apply le_max_of_le_right
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases hu : b-e/2 < x
  · rw [adjust,min_eq_right hu.le,max_eq_right (by linarith)] at hy
    rw [abs_of_pos (by linarith : 0 < x)]
    apply le_max_of_le_right
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [adjust,min_eq_left (le_of_not_gt hu),max_eq_right (le_of_not_gt hl)] at hy
  rw [abs_sub_comm]
  exact le_max_of_le_left (abs_le.mpr hy)

theorem brackets {R W c : ℝ} (hlo : 2.16+2*b < c) (hp : 0 ≤ b)
    (hd : |y| ≤ b) {m : ℕ} (hr : W-R = m*c+x)
    (hg : (17 ≤ m ∧ |x| ≤ c) ∨ (2 ≤ m ∧ |x| ≤ b)) :
    R+2.16 < R+c+y ∧ R+c+y+2.16 < W := by
  obtain ⟨ha,hb⟩ := abs_le.mp hd
  have hc : 0 ≤ c := by linarith
  refine ⟨by linarith,?_⟩
  rcases hg with ⟨hm,he⟩|⟨hm,he⟩
  · have hi : (17:ℝ) ≤ m := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right hi hc,(abs_le.mp he).1]
  have hi : (2:ℝ) ≤ m := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_right hi hc,(abs_le.mp he).1]
end

section
/-! Four secants control 6400 radial losses without summing any large rationals. -/
def loss (j : ℕ) : ℝ := 9.002 / (9999 + 2.16*j)

theorem loss_pos (j) : 0 < loss j := by unfold loss; positivity

theorem loss_bound (j) : loss j < 0.00091 := by
  unfold loss
  rw [div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem reciprocal (hd : 0 < d) (ht : 0 ≤ t) (hu : t ≤ 1600) :
    1600*(9.002 / (d+2.16*t)) ≤
      (1600-t)*(9.002/d) + t*(9.002/(d+2.16*1600)) := by
  have hv : 0 < d+2.16*t := by positivity
  have hw : 0 < d+2.16*1600 := by positivity
  field_simp
  linarith [mul_nonneg ht (sub_nonneg.mpr hu)]

theorem segment (j : ℕ) :
    2*(∑ i ∈ range 1600, loss (j+i)) ≤ 1601*loss j + 1599*loss (j+1600) := by
  have hs (i : ℕ) (hi : i ∈ range 1600) :
      1600 * loss (j+i) ≤ (1600-(i:ℝ))*loss j + i*loss (j+1600) := by
    have hu : (i:ℝ) ≤ 1600 := by exact_mod_cast (mem_range.mp hi).le
    unfold loss
    simp only [Nat.cast_add,Nat.cast_ofNat,mul_add,← add_assoc]
    exact reciprocal (by positivity) (Nat.cast_nonneg i) hu
  have hg := sum_le_sum hs
  have hi : (∑ i ∈ range 1600, (i:ℝ)) = 1279200 := by
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,hi] at hg
  norm_num only [Nat.cast_ofNat] at hg
  linarith
end

section
/-! An accumulated correction pays the entire initial parity error before the last cut. -/
def width : ℝ := 0.00091

def paid (i : ℕ) := ∑ j ∈ range i, (width-loss j)

theorem four_short {p q r s a b c d e : ℝ}
    (hp : 2*p ≤ 1601*a+1599*b) (hq : 2*q ≤ 1601*b+1599*c)
    (hr : 2*r ≤ 1601*c+1599*d) (hs : 2*s ≤ 1601*d+1599*e)
    (hg : 1601*a + 3200*(b+c+d) + 1599*e < 2*(6400*width-2.16228)) :
    p+q+r+s < 6400*width-(EPI.Tail.r-1) := by
  linarith [root_bounds.2]

theorem four_bounds_aux (n : ℕ) (hn : n=6400) :
    (∑ j ∈ range n, loss j) < 6400*width-(EPI.Tail.r-1) := by
  let F (k : ℕ) := ∑ j ∈ range k, loss j
  have estimate (j k : ℕ) (h : j+1600=k) :
      2*(F k-F j) ≤ 1601*loss j+1599*loss k := by
    subst k
    simp only [F,sum_range_add loss j 1600,add_sub_cancel_left]
    exact segment j
  have hg : 1601*loss 0 + 3200*(loss 1600+loss 3200+loss 4800) +
      1599*loss 6400 < 2*(6400*width-2.16228) := by norm_num [loss,width]
  have finish (G : ℕ → ℝ) (hG : G 0 = 0)
      (est : ∀ j k : ℕ, j+1600=k → 2*(G k-G j) ≤ 1601*loss j+1599*loss k) :
      G n < 6400*width-(EPI.Tail.r-1) := by
    rw [hn]
    have h := four_short (est 0 1600 rfl) (est 1600 3200 rfl)
      (est 3200 4800 rfl) (est 4800 6400 rfl) hg
    linarith only [h,hG]
  have h0 : F 0 = 0 := by simp [F]
  exact finish F h0 estimate

theorem paid_enough_aux (n : ℕ) (hn : n=6400) :
    EPI.Tail.r-1 ≤ paid n := by
  rw [paid,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have hcast : (n : ℝ) = 6400 := by exact_mod_cast hn
  rw [hcast]
  exact le_sub_comm.mpr (four_bounds_aux n hn).le

theorem paid_enough : EPI.Tail.r-1 ≤ paid 6400 :=
  paid_enough_aux 6400 rfl

theorem paid_step (i) : paid (i+1) = paid i + (width-loss i) := sum_range_succ _ _

theorem paid_mono : Monotone paid := by
  apply monotone_nat_of_le_succ
  intro i
  rw [paid_step]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (loss_bound i).le)

def limitAt (i : ℕ) := max width (EPI.Tail.r-1-paid i)

theorem parity_start : limitAt 0 = EPI.Tail.r-1 := by
  simp only [limitAt,paid,range_zero,sum_empty,sub_zero]
  exact max_eq_right (by unfold width; linarith [root_bounds.1])

theorem first_steps (i) : limitAt i ≤ EPI.Tail.r-1 := by
  rw [← parity_start]
  exact max_le_max le_rfl (sub_le_sub_left (paid_mono (Nat.zero_le _)) _)

theorem last_steps {i : ℕ} (h : 6400 ≤ i) : limitAt i = width :=
  max_eq_left ((sub_nonpos.mpr (paid_enough.trans (paid_mono h))).trans
    (by unfold width; norm_num))

theorem stay {i : ℕ} (hx : |x| ≤ limitAt i)
    (hy : |y-adjust width (loss i) x| ≤ loss i/2) :
    |y| ≤ width ∧ |x-y| ≤ limitAt (i+1) := by
  obtain ⟨h,l⟩ := correct (b := width) (loss_bound i).le (loss_pos i).le hy
  refine ⟨h,l.trans ?_⟩
  have he : loss i ≤ width := (loss_bound i).le
  have hp := loss_pos i
  unfold limitAt at hx ⊢
  rw [paid_step]
  refine max_le (le_max_of_le_left (by linarith)) ?_
  rcases le_max_iff.mp hx with h|h
  · exact le_max_of_le_left (by linarith)
  exact le_max_of_le_right (by linarith)
end

end
end BiranII.RadialCuts
