import BiranIIDirection

/-! Taylor symbols in two commuting coordinate directions, normalized
    by the two factorials separately. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (q : K × K) (p : A →ₐ[K] K)

omit [CharZero K] in
theorem chart_taylor_apply {r : ℕ} (a : A) (i : Fin (r+1)) :
    chartTaylor T p r a i =
      p ((T.X^i.val) ((T.Y^i.rev.val) a)) /
        ((i.val.factorial : K) * i.rev.val.factorial) := by
  simp only [chartTaylor,pi_apply,comp_apply,AlgHom.toLinearMap_apply,
    chartPartial,LinearMap.smul_apply,mul_apply_eq_comp,map_smul,smul_eq_mul]
  rw [div_eq_inv_mul]

theorem chart_binomial (a : A) (r : ℕ) :
    PowerSeries.coeff r (chartMove T p q a) = homValue (chartTaylor T p r a) q := by
  rw [chartMove,exp_coeff,direction,(direction_comm T q).add_pow,
    ← Fin.sum_univ_eq_sum_range,LinearMap.sum_apply,map_sum,div_eq_mul_inv,Finset.sum_mul]
  unfold homValue
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv]
  have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
  have hr : r-i.val = i.rev.val := by have := rev_total i; omega
  have h := split_factorials r i.val hi
      (p ((T.X^i.val) ((T.Y^i.rev.val) a))) 1
  rw [mul_one,hr,div_mul_div_comm,mul_one] at h
  rw [← (Nat.cast_commute (r.choose i.val) ((q.1 • T.X)^i.val * (q.2 • T.Y)^(r-i.val))).eq]
  simp only [hr,smul_pow,mul_apply_eq_comp,natCast_apply_eq_smul,
    LinearMap.smul_apply,map_smul,nsmul_eq_mul,map_mul,map_natCast,
    smul_eq_mul,chart_taylor_apply]
  rw [← h]
  ring

end
end BiranII
