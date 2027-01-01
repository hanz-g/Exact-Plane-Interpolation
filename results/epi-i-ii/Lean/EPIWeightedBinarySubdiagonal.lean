import EPIWeightedBinaryFrame

/-! A binary change of basis one step below its diagonal. No factorial denominators are used. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j p : ℕ} {m : ℕ → ℤ}
    {a b c d : PowerSeries K}

theorem binary_succ (v : PowerSeries (PowerSeries K)) (a b : PowerSeries K) (j : ℕ) :
    coeff (j+1) (v*binaryLine a b) = coeff j v * a + coeff (j+1) v * b := by
  rw [binaryLine,mul_add,← mul_assoc,map_add,coeff_mul_C,coeff_mul_C]
  simp

theorem binary_diag (v : PowerSeries (PowerSeries K)) (a b : PowerSeries K) (j : ℕ) :
    ∃ y, coeff j (v*binaryLine a b^j) = constantCoeff v * a^j + b*y := by
  induction j with
  | zero => exact ⟨0,by simp [coeff_zero_eq_constantCoeff]⟩
  | succ j ih =>
    obtain ⟨y,h⟩ := ih
    rw [pow_succ,← mul_assoc,binary_succ,h,pow_succ]
    exact ⟨y*a + coeff (j+1) (v*binaryLine a b^j),by ring⟩

theorem binary_below (v : PowerSeries (PowerSeries K)) (a b : PowerSeries K) (j : ℕ) :
    ∃ y, coeff j (v*binaryLine a b^(j+1)) =
      b*((j+1:ℕ)*constantCoeff v*a^j + b*y) := by
  induction j with
  | zero => exact ⟨0,by simp [binaryLine,coeff_zero_eq_constantCoeff,mul_comm]⟩
  | succ j ih =>
    obtain ⟨y,h⟩ := ih
    obtain ⟨z,t⟩ := binary_diag v a b (j+1)
    rw [pow_succ _ (j+1),← mul_assoc,binary_succ,h,t,pow_succ]
    refine ⟨y*a+z,?_⟩
    push_cast
    ring

end
end EPI.Elliptic
