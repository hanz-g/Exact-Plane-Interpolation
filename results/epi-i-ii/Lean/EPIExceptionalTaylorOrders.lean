import EPIExceptionalScalarRows

/-! Cancel the power carried by each Hasse derivative before imposing any rows. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
variable {R : Type*} [CommRing R] {n d a : ℕ}

theorem shift_hasse (c z : R) (w : Fin a → R) (j : Fin a) :
    shift c z w j = c ^ j.val * shift 1 z w j := by
  simp only [shift,entry,Finset.mul_sum,one_pow,one_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem regular_cancel {x t : R} (h : IsLeftRegular x) (n b : ℕ) :
    x^n ∣ x^b*t ↔ x^(n-b) ∣ t := by
  rcases le_total b n with u | u
  · have e : x^n = x^b * x^(n-b) := by rw [← pow_add,Nat.add_sub_of_le u]
    rw [e,(h.pow b).dvd_cancel_left]
  · rw [Nat.sub_eq_zero_of_le u,pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow x u) t) (one_dvd _)

theorem radial_hasse {x : R} (h : IsLeftRegular x) (z : R) (w : Fin a → R) (j : Fin a) :
    x^n ∣ shift (x^d) z w j ↔ x^(n-d*j.val) ∣ shift 1 z w j := by
  rw [shift_hasse,← pow_mul,regular_cancel h]

end
end EPI.Incidence.Coble.TwoWeights
