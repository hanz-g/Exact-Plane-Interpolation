import BiranIIGraded

/-! Realizing a coefficient chart by evaluating binary homogeneous forms. -/
namespace BiranII
open Module Polynomial
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

def homValue (c : Layer K k) (p : K × K) : K :=
  ∑ i, c i * p.1^i.val * p.2^i.rev.val

theorem univ_chart (c : Layer K k) (z : K) :
    homValue c (z,1) = (polynomialChart K (k+1) c).eval z := by
  have hm : polynomialChart K (k+1) c ∈ degreeLT K (k+1) :=
    ((degreeLTEquiv K (k+1)).symm c).property
  rw [eval_eq_sum_degreeLTEquiv hm]
  simp only [homValue, one_pow, mul_one]
  exact Finset.sum_congr rfl (fun i _ =>
    congrArg (fun u => u * z^i.val) (polynomialChart_coeff c i).symm)

theorem rev_total (i : Fin (k+1)) : i.val + i.rev.val = k := by
  change i.val + (k+1 - (i.val+1)) = k
  omega

theorem hom_smul (c : Layer K k) (p : K × K) (t : K) :
    homValue c (t • p) = t^k * homValue c p := by
  simp only [homValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ee : t^k = t^i.val * t^i.rev.val := by rw [← pow_add, rev_total]
  rw [ee]
  rw [mul_pow,mul_pow]
  ring

theorem affine_chart (c : Layer K k) {x y : K} (hy : y ≠ 0) :
    homValue c (x,y) = y^k * (polynomialChart K (k+1) c).eval (x/y) := by
  have e : y • (x/y, (1 : K)) = (x,y) := Prod.ext (mul_div_cancel₀ _ hy) (mul_one _)
  rw [← univ_chart, ← hom_smul, e]

theorem infinite_chart (c : Layer K k) (x : K) :
    homValue c (x,0) = c (Fin.last k) * x^k := by
  rw [homValue, Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro i _ hi
    have h : i.rev.val ≠ 0 := by
      have a := rev_total i
      have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      omega
    rw [zero_pow h, mul_zero]
  · simp

theorem shift_chart (c : Layer K k) (a : K) :
    polynomialChart K (k+1) (shift a (k+1) c) = taylor a (polynomialChart K (k+1) c) := by
  have he := (degreeLTEquiv K (k+1)).symm_apply_apply
    (taylorLT a (k+1) ((degreeLTEquiv K (k+1)).symm c))
  exact congrArg Subtype.val he

theorem taylor_top {p : K[X]} (a : K) (hp : p ∈ degreeLT K (k+1)) :
    (taylor a p).coeff k = p.coeff k := by
  by_cases hz : p = 0
  · rw [hz, map_zero]
  have d := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hp)
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ d) with hl|he
  · rw [coeff_eq_zero_of_natDegree_lt (show (taylor a p).natDegree < k by
      rw [natDegree_taylor]; exact hl),coeff_eq_zero_of_natDegree_lt hl]
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]

theorem shift_top (c : Layer K k) (a : K) :
    shift a (k+1) c (Fin.last k) = c (Fin.last k) := by
  have hm : polynomialChart K (k+1) c ∈ degreeLT K (k+1) :=
    ((degreeLTEquiv K (k+1)).symm c).property
  rw [shift_coeff,Fin.val_last,taylor_top a hm]
  exact polynomialChart_coeff c (Fin.last k)

theorem hom_shift (c : Layer K k) (a x y : K) :
    homValue (shift a (k+1) c) (x,y) = homValue c (x+a*y,y) := by
  by_cases hy : y = 0
  · rw [hy,mul_zero,add_zero,infinite_chart,infinite_chart,shift_top]
  · rw [affine_chart _ hy, affine_chart _ hy, shift_chart, taylor_eval, add_div,
      mul_div_cancel_right₀ _ hy]

theorem hom_dilate (c : Layer K k) (t : K) (ht : t ≠ 0) (x y : K) :
    homValue (dilate (k+1) t ht c) (x,y) = homValue c (t*x,y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (t^i.val * c i) * x^i.val * y^i.rev.val = c i * (t*x)^i.val * y^i.rev.val
  rw [mul_pow]
  ring

theorem hom_flip (c : Layer K k) (x y : K) :
    homValue (flipLine K (k+1) c) (x,y) = homValue c (y,x) := by
  unfold homValue
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  change c i.rev * x^i.val * y^i.rev.val = c i.rev * y^i.rev.val * x^i.rev.rev.val
  rw [Fin.rev_rev]
  ring

end
end BiranII
