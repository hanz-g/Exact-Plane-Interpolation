import Mathlib.RingTheory.Ideal.Operations

/-! A two-ideal pigeonhole estimate preserving the entire degree.
    This makes denominator clearing possible on a finite cover of the
    exceptional divisor without any choice of privileged generator. -/
namespace BiranII
variable {A : Type*} [CommRing A] {I J L : Ideal A}

theorem ideal_power_mono (h : J ≤ I) (n : ℕ) : J^n ≤ I^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih h

theorem power_union (h : J ≤ I) (g : L ≤ I) (r s : ℕ) :
    (J ⊔ L) ^ (r+s) ≤ J^r * I^s ⊔ L^s * I^r := by
  induction r generalizing s with
  | zero =>
    rw [zero_add,pow_zero,one_mul]
    exact le_sup_of_le_left (ideal_power_mono (sup_le h g) _)
  | succ r ih =>
    induction s with
    | zero =>
      rw [Nat.add_zero,pow_zero L,one_mul]
      exact le_sup_of_le_right (ideal_power_mono (sup_le h g) _)
    | succ s ig =>
      rw [Nat.add_succ,pow_succ',Ideal.sup_mul]
      apply sup_le
      · have u := ih (s+1)
        rw [Nat.add_succ,← Nat.succ_add] at u
        refine (Ideal.mul_mono_right u).trans ?_
        rw [Ideal.mul_sup]
        apply sup_le
        · rw [← mul_assoc,← pow_succ']
          exact le_sup_left
        · rw [mul_left_comm]
          exact le_sup_of_le_right (Ideal.mul_mono_right
            ((Ideal.mul_mono_left h).trans (pow_succ' I r).symm.le))
      · refine (Ideal.mul_mono_right ig).trans ?_
        rw [Ideal.mul_sup]
        apply sup_le
        · rw [mul_left_comm]
          exact le_sup_of_le_left (Ideal.mul_mono_right
            ((Ideal.mul_mono_left g).trans (pow_succ' I s).symm.le))
        · rw [← mul_assoc,← pow_succ']
          exact le_sup_right

end BiranII
