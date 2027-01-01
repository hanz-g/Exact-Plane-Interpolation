import EPI.TailDefinitions

/-! The exact fractional-part identity (4.4) for the fast deficit, including all endpoint terms. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b j : ℤ} {z : ℝ}

theorem floor_double (h : 0 ≤ b) (z : ℝ) :
    2*(floorSum b z:ℝ) =
      z*b*((b:ℝ)+1) - b - 2*b*discrepancy b.toNat z := by
  let n := b.toNat
  have y : (n:ℝ) = (b:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg h)
  have r (i : ℕ) : (⌊z+i*z⌋:ℝ) = z+i*z-Int.fract (z+i*z) := by
    rw [Int.fract]
    ring
  have u : (floorSum b z:ℝ) =
      (n:ℝ)*z + n*(n-1:ℝ)*z/2 - ∑ i ∈ range n, Int.fract (z+i*z) := by
    simp only [floorSum,Int.cast_sum,r,sum_sub_distrib,range_affine]
    rfl
  have d : (n:ℝ)*discrepancy n z = drift z z n := by
    by_cases j : n = 0
    · simp [j,drift]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr j)
  rw [u,← y]
  change 2 * _ = _ - 2 * (n:ℝ) * discrepancy n z
  rw [mul_assoc (2:ℝ) (↑n),d,drift]
  ring

theorem fast_real (d m a j : ℤ) :
    2*(fast d m a j:ℝ) = 2*j - (a:ℝ)*(2*(e d m:ℝ)+9*a-11) := by
  exact_mod_cast fast_double d m a j

set_option maxHeartbeats 600000 in
theorem fast_identity (d m : ℤ) (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    (fast d m a (floorSum b z) : ℝ)/a =
      1.5 - Δ d m a b z - σ a b z * (1+1/τ a b)/2 - τ a b * discrepancy b.toNat z := by
  have pa : (0:ℝ)<a := by exact_mod_cast ha
  have pb : (0:ℝ)<b := by exact_mod_cast hb
  rw [div_eq_iff pa.ne']
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [fast_real,floor_double hb.le]
  unfold Δ σ mass τ
  field_simp
  ring

end
end EPI.Tail
