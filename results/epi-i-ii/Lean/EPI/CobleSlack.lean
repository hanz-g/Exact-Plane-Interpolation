import EPI.CobleCone

/-! Adding any nonnegative degree allowance and arbitrary excess exceptional components preserves the conclusion. A nonzero such allowance has a strictly future projection. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {a b : Div}

theorem projected_slack (d : 0 ≤ a.1) (w : ∀ i, a.2 i ≤ 0) (h : a ≠ 0) :
    Future (projection a) := by
  have l : ∑ i, a.2 i ≤ 0 := sum_nonpos (fun i _ => w i)
  refine ⟨?_,?_⟩
  · rw [projection_degree,k_formula]
    by_contra! z
    have y : ∑ i, a.2 i = 0 := by omega
    have t := (sum_eq_zero_iff_of_nonpos (fun i _ => w i)).mp y
    exact h (Prod.ext (show a.1 = 0 by omega) (funext fun i => t i (mem_univ _)))
  have q : ∑ i, (a.2 i)^2 ≤ (∑ i, a.2 i)^2 := by
    simpa only [neg_sq,sum_neg_distrib] using
      (sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun i => -a.2 i)
        (fun i _ => neg_nonneg.mpr (w i)))
  rw [projected_square,norm_formula,k_formula]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos d l]

theorem admissible_slack (d : 0 ≤ a.1) (w : ∀ i, a.2 i ≤ 0) : Admissible a := by
  by_cases h : a = 0
  · rw [h]; exact Admissible.zero
  exact Or.inr (projected_slack d w h)

theorem Admissible.weaken (h : Admissible a) (d : a.1 ≤ b.1) (m : ∀ i, b.2 i ≤ a.2 i) :
    Admissible b := by
  have l : Admissible (b-a) := admissible_slack (sub_nonneg.mpr d)
    (fun i => sub_nonpos.mpr (m i))
  simpa only [add_sub_cancel] using h.add l

end
end EPI.Incidence.Coble
