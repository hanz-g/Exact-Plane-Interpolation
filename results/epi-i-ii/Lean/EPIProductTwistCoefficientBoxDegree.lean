import EPIProductTwistCoefficientBox
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Equivalence of the exact rectangular coefficient-box submodule
and the manuscript's two ordinary polynomial degree constraints. -/
noncomputable section
namespace EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem mem_coefficientBox_iff_degree_bounds (h q : ℕ) (p : (K[X])[X]) :
    p ∈ coefficientBox K h q ↔
      p.natDegree ≤ q ∧ (∀ k : ℕ, (p.coeff k).natDegree ≤ h) := by
  rw [mem_coefficientBox_iff]
  constructor
  · intro hp
    refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_,fun k =>
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hp j k (Or.inl hj))⟩
    intro k hk
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    change (p.coeff k).coeff j = (0 : K[X]).coeff j
    rw [Polynomial.coeff_zero]
    exact hp j k (Or.inr hk)
  · rintro ⟨hq,hh⟩ j k (hj|hk)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hh k).trans_lt hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk),Polynomial.coeff_zero]

end EPI.ProductTwistCoefficientBox
