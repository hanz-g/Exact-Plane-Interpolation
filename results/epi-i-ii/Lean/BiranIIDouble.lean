import BiranIIBinomial

/-! Composition rule for normalized mixed derivatives. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A)

theorem factorial_split (K : Type*) [Field K] [CharZero K] (m i : ℕ) :
    (m.factorial : K)⁻¹ * (i.factorial : K)⁻¹ =
      ((m+i).choose i : K) * ((m+i).factorial : K)⁻¹ := by
  have e := split_factorials (m+i) i (Nat.le_add_left i m) (1:K) 1
  rw [Nat.add_sub_cancel,mul_one,mul_one,one_div,one_div,div_eq_mul_inv] at e
  simpa only [mul_comm] using e.symm

theorem chart_double (m n i j : ℕ) (a : A) :
    chartPartial T m n (chartPartial T i j a) =
      (((m+i).choose i : K) * (n+j).choose j) • (chartPartial T (m+i) (n+j) a) := by
  have e : (T.X ^ m * T.Y ^ n) * (T.X ^ i * T.Y ^ j) = T.X ^ (m+i) * T.Y ^ (n+j) := by
    rw [pow_add,pow_add,← mul_assoc,mul_assoc (T.X^m),
      (T.comm.symm.pow_pow n i).eq,← mul_assoc,mul_assoc]
  simp only [chartPartial,LinearMap.smul_apply,map_smul,smul_smul]
  rw [← mul_apply_eq_comp,e]
  congr 1
  rw [mul_inv,mul_inv,mul_inv]
  rw [show (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ * ((m.factorial:K)⁻¹ * (n.factorial:K)⁻¹)
      = (m.factorial : K)⁻¹ * (i.factorial:K)⁻¹ * ((n.factorial:K)⁻¹ * (j.factorial:K)⁻¹)
    by ring]
  rw [factorial_split,factorial_split]
  ring

end
end BiranII
