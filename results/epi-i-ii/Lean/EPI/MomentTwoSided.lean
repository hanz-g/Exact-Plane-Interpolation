import EPI.MomentBalance

/-! A single leading-coefficient argument controls both kernel and cokernel. It uses only the lower bound on the difference of source and target dimensions. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap
variable {K X : Type*} [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {a : ℕ} {R T : ℕ → ℤ}

variable {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K X]
    [FiniteDimensional K Y] {f : X →ₗ[K] Y} {c : Coefficients K (ker f)}

theorem defects (h : Leading a R T c)
    (e : balance a R T ≤ (finrank K X:ℤ) - finrank K Y) :
    finrank K (ker f) ≤ excess a R T ∧
    finrank K (Y ⧸ LinearMap.range f) ≤ shortage a R T := by
  have u := h.bound
  have i := f.finrank_range_add_finrank_ker
  have j := (LinearMap.range f).finrank_quotient_add_finrank
  have := defect_identity a R T
  exact ⟨u,by omega⟩

omit [FiniteDimensional K Y] in
theorem lower (h : Leading a R T c) (r : Decreasing a R) (d : Dominates a R T) :
    Function.Injective f := by
  have v := h.bound
  rw [(excess_zero r).mpr d] at v
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero v))

theorem upper (h : Leading a R T c) (r : Decreasing a R) (d : Dominates a T R)
    (e : balance a R T ≤ (finrank K X:ℤ) - finrank K Y) : Function.Surjective f := by
  have v := (defects h e).2
  rw [(shortage_zero r).mpr d] at v
  have j := (LinearMap.range f).finrank_quotient_add_finrank
  exact range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

theorem maximal (h : Leading a R T c) (r : Decreasing a R)
    (e : balance a R T ≤ (finrank K X:ℤ) - finrank K Y)
    (d : (∀ i : Fin a, R i.val ≤ ordered a T i) ∨
      (∀ i : Fin a, ordered a T i ≤ R i.val)) :
    Function.Injective f ∨ Function.Surjective f := by
  rcases d with l|u
  · apply Or.inl
    exact lower h r (dominance_iff_sorted.mpr fun i => (r.ordered i).trans_le (l i))
  · apply Or.inr
    exact upper h r (dominance_iff_sorted.mpr fun i => (u i).trans_eq (r.ordered i).symm) e

end
end EPI.Moment
