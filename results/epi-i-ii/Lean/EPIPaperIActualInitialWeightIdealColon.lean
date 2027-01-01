import EPIPaperIActualInitialWeightIdealDivision

/-! The exact colon by t^r holds across any number of blocks. Only x and t modulo x need to be non-zero-divisors, in this order. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open RingTheory.Sequence
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] (x t : R)



theorem weight_x {ν w : ℕ} {b : R} (h : b ∈ initialWeightIdeal x t ν (w-ν)) :
    x*b ∈ initialWeightIdeal x t ν w := by
  have n : x ∈ initialWeightIdeal x t ν ν :=
    Ideal.subset_span ⟨1,0,by simp,by simp⟩
  exact initialWeightIdeal_antitone x t ν (show w ≤ ν + (w-ν) by omega)
    (initialWeightIdeal_mul_le x t ν _ _ (Ideal.mul_mem_mul n h))

theorem weight_t {ν w : ℕ} (r : ℕ) {b : R} (h : b ∈ initialWeightIdeal x t ν w) :
    t^r*b ∈ initialWeightIdeal x t ν (w+r) := by
  rw [add_comm w r]
  exact initialWeightIdeal_mul_le x t ν _ _ (Ideal.mul_mem_mul (weight_parameter x t ν r) h)

theorem weight_colon (ν : ℕ) (hν : 0 < ν) (p : IsWeaklyRegular R [x,t])
    (w r : ℕ) (b : R) :
    t^r*b ∈ initialWeightIdeal x t ν (w+r) ↔ b ∈ initialWeightIdeal x t ν w := by
  induction w using Nat.strong_induction_on generalizing b with
  | ind w ih =>
    refine ⟨fun k => ?_,weight_t x t r⟩
    obtain ⟨z,hz,y,hy⟩ := weight_divide x t ν _ k
    have d : t^r * (b - t^w*y) = x*z := by
      rw [mul_sub,hy,add_comm w r,pow_add,mul_assoc,add_sub_cancel_right]
    obtain ⟨v,g,rfl⟩ := weight_pair_cancel x t p r d
    have m : v ∈ initialWeightIdeal x t ν (w-ν) := by
      by_cases l : ν < w
      · apply (ih (w-ν) (by omega) v).mp
        rwa [show w-ν+r = w+r-ν by omega]
      rw [Nat.sub_eq_zero_of_le (by omega : w ≤ ν)]
      exact Ideal.mem_of_dvd _ (one_dvd _) (by simpa using weight_parameter x t ν 0)
    rw [sub_eq_iff_eq_add.mp g]
    exact Ideal.add_mem _ (weight_x x t m)
      (Ideal.mem_of_dvd _ (dvd_mul_right _ _) (weight_parameter x t ν w))

theorem initialWeightIdeal_remainder_shift_mem_iff (ν m r : ℕ) (hr : r < ν)
    (p : IsWeaklyRegular R [x,t]) (b : R) :
    t^r*b ∈ initialWeightIdeal x t ν (ν*m+r+1) ↔ b ∈ initialWeightIdeal x t ν (ν*m+1) := by
  rw [add_right_comm,weight_colon x t ν (by omega) p]

end EPIPaperI.ActualInitialWeightIdeals
