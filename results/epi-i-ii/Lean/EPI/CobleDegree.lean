import EPI.CobleHalf

/-! A nonzero orthogonal vector of nonnegative square and degree at least −2 has degree at least three. The zero alternative for the comparison would already violate the finite test. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

variable {K : Type*} [Field K] {v : Ten → K × K} {a b z : Div}

theorem degree_zero (h : z.1 = 0) (t : 0 ≤ norm z) : z = 0 := by
  rw [norm_formula,h] at t
  have n : ∀ i ∈ (univ : Finset Ten), 0 ≤ z.2 i ^ 2 := fun _ _ => sq_nonneg _
  have e := (sum_eq_zero_iff_of_nonneg n).mp
    (le_antisymm (show ∑ i, z.2 i ^ 2 ≤ 0 by simpa using t) (sum_nonneg n))
  exact Prod.ext h (funext fun i => sq_eq_zero_iff.mp (e i (mem_univ _)))

theorem square_ge (z : Div) :
    (∑ i, z.2 i) ≤ ∑ i, z.2 i ^ 2 ∧ -(∑ i, z.2 i) ≤ ∑ i, z.2 i ^ 2 := by
  have h (n : ℤ) : n ≤ n^2 := by
    rcases lt_or_ge n 1 with b|b
    · exact (show n ≤ 0 by omega).trans (sq_nonneg _)
    nlinarith
  rw [← sum_neg_distrib]
  exact ⟨sum_le_sum fun _ _ => h _,sum_le_sum fun i _ => by simpa using h (-z.2 i)⟩

theorem least_degree (l : -2 ≤ z.1) (t : 0 ≤ norm z) (u : Kdot z = 0)
    (e : z ≠ 0) : 3 ≤ z.1 := by
  have f : z.1 ≠ 0 := fun h => e (degree_zero h t)
  by_contra! h
  rw [norm_formula] at t
  rw [k_formula] at u
  obtain ⟨p,q⟩ := square_ge z
  interval_cases z.1 <;> norm_num at * <;> omega

theorem Comparison.degree (c : Comparison v a b) (r : Root a) (t : Effective v a) :
    3 ≤ (half a b).1 := by
  obtain ⟨u,_,l⟩ := c.half_data r
  apply least_degree _ l u
  · intro h
    have e := c.twice.symm
    rw [h,zero_add] at e
    exact c.excluded.2 ((eq_neg_of_add_eq_zero_left e) ▸ t)
  change -2 ≤ (a.1+b.1)/2
  have := c.bound
  have := t.positive r
  omega

end
end EPI.Incidence.Coble
