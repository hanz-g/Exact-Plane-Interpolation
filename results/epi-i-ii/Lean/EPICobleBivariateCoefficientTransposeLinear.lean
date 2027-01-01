import EPICobleBivariatePolynomialCoefficientTable
import EPIProductTwistCoefficientBox

/-! Native bivariate coefficient transpose is linear over the same K
and reads the literal, untruncated coefficient in its required range.
This enables a linear rank comparison after the actual inverse (13.5)
polynomial has been constructed. -/
noncomputable section
namespace EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def bivariateBaseCoefficientLinear (q j : ℕ) : ((K[X])[X]) →ₗ[K] K[X] where
  toFun p := bivariateBaseCoefficient K p q j
  map_add' p r := by
    unfold bivariateBaseCoefficient
    simp only [Polynomial.coeff_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c p := by
    change bivariateBaseCoefficient K (c • p) q j = c • bivariateBaseCoefficient K p q j
    unfold bivariateBaseCoefficient
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hh : (((c • p).coeff k).coeff j) = c • ((p.coeff k).coeff j) :=
      (congrArg (fun a : K[X] => a.coeff j)
        (AddMonoidAlgebra.coeff_smul_apply c p k)).trans
        (AddMonoidAlgebra.coeff_smul_apply c (p.coeff k) j)
    rw [hh,smul_eq_mul,map_mul,Polynomial.smul_eq_C_mul]
    exact mul_assoc _ _ _

theorem bivariate_base_coefficient_read (p : (K[X])[X]) (q j k : ℕ) (hk : k ≤ q) :
    (bivariateBaseCoefficient K p q j).coeff k = (p.coeff k).coeff j := by
  classical
  rw [bivariateBaseCoefficient,Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_eq_same]
  · intro l _ hl
    rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_eq_of_ne hl.symm]

end EPI.CobleBivariatePolynomialCoefficientTable
