import EPI.MomentAutomatic

/-! Clear the first ends explicitly. Any finite number of nondecreasing pole sequences works, including the three ends of I §§6–7. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K I : Type*} [Field K] [Fintype I] {a : ℕ}

def total (P : I → ℕ → ℤ) (j : ℕ) := ∑ i, P i j

def clear (a : ℕ) (P : I → ℕ → ℤ) (b : I → K) (j : ℕ) :=
  ∏ i, (X - C (b i))^(P i (a-1)-P i j).toNat

theorem at_zero (x : K) (w : x ≠ 0) : IsCoprime (X-C x) X := by
  refine ⟨-C x⁻¹,C x⁻¹,?_⟩
  calc
    _ = C x⁻¹*C x := by ring
    _ = 1 := by rw [← map_mul,inv_mul_cancel₀ w,map_one]

theorem clear_chain {P : I → ℕ → ℤ} {b : I → K} (u : ∀ i, b i ≠ 0)
    (g : ∀ i j k, j ≤ k → k < a → P i j ≤ P i k) :
    Chain a (total P) (clear a P b) := by
  constructor
  · intro j _
    exact IsCoprime.prod_left fun i _ => (at_zero _ (u i)).pow_left
  · intro j _
    exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  · intro j t
    rw [clear,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)),
      Nat.cast_sum,total,total,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one,Int.toNat_sub_of_le]
    exact g i j (a-1) (by omega) (by omega)
  · intro j k v w
    apply prod_dvd_prod_of_dvd
    intro i _
    have := g i j k v w
    exact pow_dvd_pow _ (by omega)

end
end EPI.Moment.Line
