import EPIEllipticFrameOrder

/-! The first failing Taylor coefficient is multiplied by a nonzero diagonal entry. No inverse is needed. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j t k : ℕ} {m : ℕ → ℤ}

variable {M : ℕ → ℕ → PowerSeries K} {x : ℕ → PowerSeries K}

structure RowAction (n : ℕ) (m : ℕ → ℤ) (M : ℕ → ℕ → PowerSeries K) : Prop where
  move : ∀ i ≤ n, ∀ j ≤ n, ∀ t : ℕ, coeff t (M i j) ≠ 0 →
    (j ≤ i ∨ 0 < t) ∧ m i ≤ m j + t
  main : ∀ i ≤ n, constantCoeff (M i i) ≠ 0

theorem Frame.onStair (f : Frame n M) (s : Stair n m) : RowAction n m M where
  move i a j b t h := by
    have u := s i a j b
    have : j ≤ i+t := le_of_not_gt fun e => h (f.cost i a j b t e)
    omega
  main := f.main

theorem RowAction.first (f : RowAction n m M) (a : i ≤ n) (c : (k:ℤ) < m i)
    (prev : ∀ u < k, ∀ j ≤ n, (u:ℤ) < m j → coeff u (x j) = 0)
    (row : ∀ j < i, (k:ℤ) < m j → coeff k (x j) = 0) :
    coeff k (combineRows n M x i) = constantCoeff (M i i) * coeff k (x i) := by
  rw [combineRows,map_sum]
  have d : ∀ j ≤ n, ∀ r ∈ antidiagonal k, j ≠ i ∨ r ≠ (0,k) →
      coeff r.1 (M i j) * coeff r.2 (x j) = 0 := by
    rintro j b ⟨t,u⟩ v w
    have e : t+u = k := mem_antidiagonal.mp v
    change coeff t (M i j) * coeff u (x j) = 0
    by_cases l : coeff t (M i j) = 0
    · rw [l,zero_mul]
    apply mul_eq_zero_of_right
    have r := f.move i a j b t l
    have z : (u:ℤ) < m j := by omega
    by_cases d0 : u = k
    · subst u
      have h : j ≠ i := w.resolve_right (by simp [show t = 0 by omega])
      exact row j (by omega) z
    exact prev u (by omega) j b z
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),coeff_mul,
    sum_eq_single_of_mem (0,k) (mem_antidiagonal.mpr (zero_add k)),coeff_zero_eq_constantCoeff]
  · intro r v w
    exact d i a r v (.inr w)
  intro j b w
  rw [coeff_mul]
  exact sum_eq_zero fun r v => d j (Nat.lt_succ_iff.mp (mem_range.mp b)) r v (.inl w)

end
end EPI.Elliptic
