import EPIPaperIInwardRounding

/-! An integral gap of one in the self-intersection is enough. A single translated system supplies the test. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

theorem Inward.rounding (a : Inward w t m) (v : (d:ℝ) ≤ ∑ i, w i*b i) :
    2*(t*d) ≤ (∑ i, (2*m i+1)*b i) + 3*∑ i, b i := by
  have j : t*d ≤ ∑ i, (m i+2)*b i := by
    have f := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) t)
    rw [Finset.mul_sum] at f
    have e : (t:ℝ)*d ≤ ∑ i, ((m i:ℝ)+2)*b i := by
      refine f.trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (a i).2.2 (Nat.cast_nonneg _)
    exact_mod_cast e
  refine (Nat.mul_le_mul_left 2 j).trans_eq ?_
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def shiftSize (b : ι → ℕ) (d : ℕ) := 3*(d+∑ i, b i)+1

theorem square_of_shift (a : Inward w t m) (s : radius w = 1)
    (v : (d:ℝ) ≤ ∑ i, w i*b i) (e : 0 < planeDim b p (d+1))
    (h : planeExact (fun i => m i+shiftSize b d*b i) p (t+shiftSize b d*d+1)) :
    ∑ i, b i ^ 2 ≤ d^2 := by
  let k := shiftSize b d
  have f := translated_contact (k:=k) e (a.surplus s) (Nat.succ_pos _) h
  have r := a.rounding v
  by_contra! g
  have j := Nat.mul_le_mul_left k (show d^2+1 ≤ ∑ i, b i ^ 2 from g)
  rw [mul_add,mul_one] at j
  have u : 3*d+3*∑ i, b i < k := by unfold k shiftSize; omega
  rw [add_mul, mul_assoc 2] at f
  omega

theorem contact_equal (s : radius w = 1) (v : (d:ℝ) ≤ ∑ i, w i*b i)
    (e : ∑ i, b i ^ 2 ≤ d^2) : realOrders b = (d:ℝ) • w := by
  have l : (∑ i, (b i:ℝ)^2) ≤ (d:ℝ)^2 := by exact_mod_cast e
  have g : ∑ i, ((b i:ℝ)-d*w i)^2 = (∑ i, (b i:ℝ)^2) -
      2*d*(∑ i, w i*b i) + (d:ℝ)^2*∑ i, w i^2 := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← radius_sq w,s,one_pow] at g
  have j : ∑ i, ((b i:ℝ)-d*w i)^2 = 0 := le_antisymm
    (by nlinarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) d)])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp j i (Finset.mem_univ _)))

end
end EPI.Directional
