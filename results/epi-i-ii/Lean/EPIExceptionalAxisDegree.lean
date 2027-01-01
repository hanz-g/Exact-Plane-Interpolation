import EPIExceptionalPolynomialRemainder

/-! The top coefficient on the retained chart is exactly the
constant term of the other strict equation. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
universe u
variable {K : Type u} [Field K]

open PlaneBlowup
variable {z : K × K} {m : ℕ} {f : Bin K}

theorem axis_C (a : K) : onAxis K (C a) = Polynomial.C a := aeval_C _ _

theorem axis_cut (i : Fin 2) (g : Bin K) (n m : ℕ) :
    (onAxis K (cut i m g)).coeff n =
      ∑ e ∈ g.support, if e.degree ≤ m ∧ n = e i.rev then g.coeff e else 0 := by
  rw [PlaneBlowup.cut,map_sum,Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul,map_mul,map_pow,map_pow,axis_first,axis_second,axis_C]
  by_cases h : e.degree ≤ m
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one,Polynomial.coeff_C_mul_X_pow]
    simp only [h,true_and]
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_not_ge h)),h]

theorem axis_bound (i : Fin 2) (g : Bin K) (m : ℕ) :
    (onAxis K (cut i m g)).degree ≤ m := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro n hn
  have t : m < n := WithBot.coe_lt_coe.mp hn
  rw [axis_cut]
  apply Finset.sum_eq_zero
  intro e _
  rw [ite_eq_right]
  rw [degree_eq]
  fin_cases i <;> simp <;> omega

theorem axis_top (h : f ∈ markedIdeal z ^ m) :
    (onAxis K (strict z 0 m f)).coeff m = constantCoeff (strict z 1 m f) := by
  rw [strict,strict,atPoint_eq,axis_cut,show Fin.rev (0 : Fin 2) = 1 by decide,
    PlaneBlowup.cut,map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := le_of_not_gt (fun t => mem_support_iff.mp he (low h e t))
  rw [map_mul,map_mul,map_pow,map_pow,constantCoeff_C,constantCoeff_X,constantCoeff_X,
    show Fin.rev (1 : Fin 2) = 0 by decide]
  have t := degree_eq e
  by_cases hd : e.degree ≤ m
  · rw [Nat.sub_eq_zero_of_le hd,pow_zero,mul_one,zero_pow_eq]
    simp only [hd,true_and,show (m = e 1) ↔ (e 0 = 0) by omega]
    split <;> simp
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_not_ge hd)),hd]

theorem axis_degree (h : f ∈ markedIdeal z ^ m)
    (u : IsUnit (constantCoeff (strict z 1 m f))) :
    (onAxis K (strict z 0 m f)).degree = m :=
  Polynomial.degree_eq_of_le_of_coeff_ne_zero (axis_bound _ _ _)
    (by rw [axis_top h];exact u.ne_zero)

end
end EPI.Incidence.Coble.TwoWeights.Radial
