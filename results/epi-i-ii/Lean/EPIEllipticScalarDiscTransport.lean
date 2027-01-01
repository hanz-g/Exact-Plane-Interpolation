import EPIEllipticTateLineExtendedVanish
import EPIPaperICommonSymmetricChartEquations

/-! The marked test passes through any homomorphism of pointed discs, including ramified substitutions. Multiplication by one common factor is harmless. -/
namespace EPI.Elliptic.Scalar
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights PowerSeries
variable {K S : Type*} [Field K] [Field S] {n : ℕ} {u : ℕ → ℕ}
    {l : ℕ → ℤ} {t b c : PowerSeries K} {v : Rows K n}


theorem weights_monotone (h : Stair n l) : Monotone (weights n l) := by
  intro i j e
  have r := h (n-i) (by omega) (n-j) (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : n-j ≤ n-i)] at r
  exact Int.toNat_le_toNat (by simpa using r)

theorem test.map (h : test t c u v) (φ : PowerSeries K →+* PowerSeries S)
    {y : PowerSeries S} (d : y ∣ φ t) : test y (φ c) u (φ ∘ v) := by
  intro i
  have e := map_dvd φ (h i)
  rw [map_pow,map_shift,map_one,map_neg] at e
  exact (pow_dvd_pow_of_dvd d _).trans e

theorem test.mul (h : test t c u v) (g : PowerSeries K) :
    test t c u (fun i => g * v i) := by
  intro i
  have e := dvd_mul_of_dvd_right (h i) g
  simpa only [shift,Finset.mul_sum,mul_assoc] using e

theorem test.diag (h : test t c u v) (b : PowerSeries K) (ht : t ≠ 0)
    (r : t ∣ b-1) (s : Monotone u) : test t c u (fun i => v i * b^i.val) := by
  have d : t ∣ b*c - c := by
    rw [← sub_one_mul]
    exact dvd_mul_of_dvd_left r _
  have e := (test_congr ht d s v).mpr h
  rw [show (fun i => v i * b^i.val) = shift b 0 v by funext i; rw [BinaryFrame.diagonal]]
  intro i
  rw [shift_comp,mul_one,mul_neg,add_zero,
    show shift b (-(b*c)) v = shift b 0 (shift 1 (-(b*c)) v)
      by rw [shift_comp,one_mul,mul_zero,zero_add],BinaryFrame.diagonal]
  exact dvd_mul_of_dvd_left (e i) _

end
end EPI.Elliptic.Scalar
