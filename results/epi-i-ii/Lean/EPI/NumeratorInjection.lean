import EPI.SexticNumerator

/-! Before dividing by the contact factors the map is already
injective. The first nonzero power of z−y² recovers the top slice. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d : ℕ}
variable {K : Type*} [Field K]

theorem product_nonzero (b : Contact → K) : product b ≠ 0 :=
  (monic_prod_X_sub_C b _).ne_zero

theorem slide_L : taylor (X^2) (L K) = X := by
  rw [L,map_sub,taylor_X,taylor_C,add_sub_cancel_right]

variable [CharZero K] [IsAlgClosed K]

theorem slide_E (c : K) :
    (taylor (X^2) (E c)).eval 0 = product (param c) ^ 2 := by
  rw [E,taylor_mul,map_add,taylor_mul,slide_L,taylor_C,taylor_C,
    eval_mul,eval_add,eval_mul,eval_C,eval_C,eval_X,mul_zero,add_zero,sq]

theorem slide_form (c : K) (a : BasisIndex d) :
    Initial (d/6-power a) (tr c a * (product (param c)^2)^power a)
      (taylor (X^2) (form c a)) := by
  rw [form,taylor_mul,taylor_mul,taylor_pow,taylor_pow,taylor_C,slide_L]
  have z : Initial 0 (tr c a) (C (tr c a)) := Initial.at_zero eval_C
  have e : Initial 0 (product (param c)^2) (taylor (X^2) (E c)) :=
    Initial.at_zero (slide_E c)
  simpa only [zero_add,zero_mul,add_zero,mul_one] using
    (z.mul (Initial.boundary (n := d/6-power a))).mul (e.pow (power a))

theorem top_coeff (c : K) (v : BasisIndex d → K) (a : BasisIndex d)
    (h : ∀ b, v b ≠ 0 → power b ≤ power a) :
    (taylor (X^2) (numerator c d v)).coeff (d/6-power a) =
      sliceSum c v (power a) * (product (param c)^2)^power a := by
  rw [num_eq,map_sum,finsetSum_coeff,sliceSum,slice,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [taylor_mul,taylor_C,coeff_C_mul]
  split
  · rename_i g
    rw [← g,(slide_form c b).coeff,mul_assoc]
  rename_i g
  by_cases z : v b = 0
  · rw [z,map_zero,zero_mul]
  have l := h b z
  have f := power_le a
  rw [((slide_form c b).drop (show d/6-power a < d/6-power b by omega)).coeff,mul_zero]

theorem num_inj (c : K) (d : ℕ) : Function.Injective (numerator c d) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v h
  by_contra hv
  obtain ⟨a,ha,g⟩ := top_slice hv
  have z := top_coeff c v a g
  rw [h,map_zero,coeff_zero] at z
  exact mul_ne_zero (sliceSum_ne c v a ha)
    (pow_ne_zero _ (pow_ne_zero 2 (product_nonzero _))) z.symm

end
end EPI.Roster.Direct
