import EPI.TailDiscrepancy

/-! The same ten rational centers cover more speeds and shorter sums -/
namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


/-- No reduced-denominator hypothesis is needed for the discrepancy bound. -/
theorem ten_centers {n : ℕ} (b : 9000 ≤ n) {z : ℝ} (lower : 0.404 ≤ z)
    (upper : z ≤ 0.4151) : |discrepancy n z| ≤ 0.0325 := by
  have a : (9000:ℝ) ≤ n := by exact_mod_cast b
  have r : 1/(n:ℝ) ≤ 1/9000 := one_div_le_one_div_of_le (by norm_num) a
  have cost (p q : ℕ) (c : Nat.Coprime p q) (d : 1 < q)
      (k : z-(p:ℝ)/q ≤ (0.065-1/q)/(q-1)-1/9000 ∧
        (p:ℝ)/q-z ≤ (0.065-1/q)/(q-1)-1/9000) : |discrepancy n z| ≤ 0.0325 := by
    apply (discrepancy_bound c (by omega) (by omega : 0 < n) z).trans
    have v : 0 < (q:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast d)
    have h : |z-(p:ℝ)/q|+1/n ≤ (0.065-1/q)/(q-1) := by
      rw [abs_eq_max_neg,← max_add_add_right, max_le_iff]
      constructor <;> linarith only [r,k.1,k.2]
    have t := (le_div_iff₀ v).mp h
    rw [show (1:ℝ)/(2*q) = (1/q)/2 by ring]
    linarith only [t]
  rcases le_or_gt z 0.405464 with y|y0
  · exact cost 17 42 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [lower,y])
  rcases le_or_gt z 0.406835 with y|y1
  · exact cost 13 32 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y0,y])
  rcases le_or_gt z 0.408322 with y|y2
  · exact cost 11 27 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y1,y])
  rcases le_or_gt z 0.409621 with y|y3
  · exact cost 9 22 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y2,y])
  rcases le_or_gt z 0.410991 with y|y4
  · exact cost 16 39 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y3,y])
  rcases le_or_gt z 0.411559 with y|y5
  · exact cost 44 107 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y4,y])
  rcases le_or_gt z 0.412028 with y|y6
  · exact cost 7 17 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y5,y])
  rcases le_or_gt z 0.413097 with y|y7
  · exact cost 26 63 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y6,y])
  rcases le_or_gt z 0.414746 with y|y8
  · exact cost 12 29 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y7,y])
  have y := upper
  exact cost 27 65 (by decide) (by decide) (by
      norm_num
      constructor <;> linarith only [y8,y])

end
end EPI.Mixed.Effective
