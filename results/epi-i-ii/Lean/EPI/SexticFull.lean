import EPI.SexticDiagonal

/-! Restoring all constant tests changes neither the kernel nor
the rank when H+2Q ≤ 20U. -/
namespace EPI.Sextic.Sample
open Matrix Polynomial Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

variable {H Q U L : ℕ}

def constantRows (H Q U : ℕ) : Matrix (Fin 5 × Fin 2) (Col H Q) F :=
  .of fun a ij => entry H U (atBranch a.1) ij.1.val ij.2.val (.matchAt a.2 0)

def allRows (H Q U L : ℕ) :=
  (complete H Q U L).fromRows (constantRows H Q U)

theorem pair_sum (v : Col H Q → F) (a : F) (U : ℕ) :
    ∑ b, factorAt U a (weight b) 0 * v b =
      (trace v).eval a / P.eval (-a)^U := by
  rw [trace,eval_finsetSum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [factorAt,pow_zero,mul_one,eval_monomial,div_eq_mul_inv]
  ring

theorem constant_formula (v : Col H Q → F) (j i) :
    (constantRows H Q U *ᵥ v) (j,i) =
      (trace v).eval (atBranch j i false) / P.eval (-atBranch j i false)^U -
      (trace v).eval (atBranch j i true) / P.eval (-atBranch j i true)^U := by
  have c₀ (b : Col H Q) : (signed H b.1.val).coeff 0 = 1 := by
    simp [signed,coeff_zero_eq_eval_zero]
  rw [← pair_sum,← pair_sum,← Finset.sum_sub_distrib,mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [constantRows,of_apply,entry,c₀,one_mul,sub_mul]
  rfl

theorem ratio (v : Col H Q → F) {t : F}
    (he : trace v = Cubic.divisor opposite (fun _ => U) * C t) (j i s) :
    (trace v).eval (atBranch j i s) / P.eval (-atBranch j i s)^U = t := by
  have h : value (-atBranch j i s) ≠ 0 := (numbers j i s).1
  rw [he,Cubic.divisor,eval_mul,eval_C,eval_prod,value_eq]
  simp only [eval_pow,eval_sub,eval_X,eval_C]
  rw [Finset.prod_pow,contact_prod,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero U h)]

theorem constant_zero (v : Col H Q → F) (hv : complete H Q U L *ᵥ v = 0)
    (hd : H+2*Q ≤ 20*U) : constantRows H Q U *ᵥ v = 0 := by
  obtain ⟨t,he⟩ := trace_shape v hv hd
  funext ⟨j,i⟩
  rw [constant_formula,ratio v he,ratio v he,sub_self]
  rfl

theorem kernel_eq (H Q U L : ℕ) (hd : H+2*Q ≤ 20*U) :
    ker (allRows H Q U L).mulVecLin = ker (complete H Q U L).mulVecLin := by
  ext v
  simp only [mem_ker,mulVecLin_apply,allRows,fromRows_mulVec]
  constructor
  · intro h
    exact funext fun i => congrFun h (.inl i)
  · intro h
    rw [constant_zero v h hd,h]
    funext i
    cases i <;> rfl

theorem rank_eq (H Q U L : ℕ) (hd : H+2*Q ≤ 20*U) :
    (allRows H Q U L).rank = (complete H Q U L).rank := by
  have a := (allRows H Q U L).mulVecLin.finrank_range_add_finrank_ker
  have b := (complete H Q U L).mulVecLin.finrank_range_add_finrank_ker
  rw [kernel_eq H Q U L hd,finrank_range_mulVecLin] at a
  rw [finrank_range_mulVecLin] at b
  omega

end
end EPI.Sextic.Sample
