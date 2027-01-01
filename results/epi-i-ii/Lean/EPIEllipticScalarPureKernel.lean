import EPIPaperIScalarCopyCoordinates

/-! A single section with suitably high contact in the last coordinate gives a binomial kernel vector whenever all rows are copies of the same line. -/
namespace EPI.Elliptic.Scalar
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights PowerSeries
variable {K S : Type*} [Field K] [Field S] {n : ℕ} {u : ℕ → ℕ}
    {l : ℕ → ℤ} {t b c : PowerSeries K} {v : Rows K n}


def pureTop (n : ℕ) (t : PowerSeries K) : Rows K n :=
  shift 1 1 (Pi.single (Fin.last n) t)

theorem pureTop_entry (t : PowerSeries K) (i : Fin (n+1)) :
    pureTop n t i = (n.choose i.val : K) • t := by
  rw [pureTop,shift,Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · simp [entry,mul_comm,smul_eq_C_mul]
  intro j _ f
  rw [Pi.single_eq_of_ne f,zero_mul]

theorem pureTop_last (n : ℕ) (t : PowerSeries K) : pureTop n t (Fin.last n) = t := by
  simp [pureTop_entry]

theorem pureTop_test (z : X^(u n) ∣ t) : test X 1 u (pureTop n t) := by
  intro i
  rw [pureTop,shift_comp,one_mul,one_mul,neg_add_cancel,shift_id]
  by_cases h : i = Fin.last n
  · subst i
    simpa using z
  rw [Pi.single_eq_of_ne h]
  exact dvd_zero _

end
end EPI.Elliptic.Scalar
