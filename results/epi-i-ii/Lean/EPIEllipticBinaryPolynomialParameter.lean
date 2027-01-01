import EPIEllipticBinaryFiniteParameter
import EPIEllipticBinaryThreePolynomials

/-! Keep a tangent even for jets of length one. Compute every substituted series by polynomial composition. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n d : ℕ} (e : PowerSeries K ≃ₐ[K] PowerSeries K)
variable {p : PowerSeries K}


def SmallParam (d : ℕ) (p : Polynomial K) : Prop :=
  p.natDegree < max 2 d ∧ p.coeff 0 = 0 ∧ p.coeff 1 ≠ 0

theorem cap_parameter (d : ℕ) :
    SmallParam d (trunc (max 2 d) (e X)) ∧
    X^d ∣ e X - ((trunc (max 2 d) (e X)) : PowerSeries K) := by
  have a : 0 < max 2 d := by omega
  refine ⟨⟨(reduce_shift (e X) a).1,?_,?_⟩,?_⟩
  · rw [coeff_trunc,ite_eq_left a,coeff_zero_eq_constantCoeff_apply]
    exact (parameter_tangent e).1
  · rw [coeff_trunc,ite_eq_left (by omega)]
    exact (parameter_tangent e).2
  exact dvd_trans (pow_dvd_pow X (le_max_right 2 d)) (reduce_shift (e X) a).2

theorem SmallParam.automorphism {P : Polynomial K} (h : SmallParam d P) :
    ∃ e : PowerSeries K ≃ₐ[K] PowerSeries K, e X = (P : PowerSeries K) := by
  apply disc_exists
  · rw [Polynomial.constantCoeff_coe,h.2.1]
  · rw [Polynomial.coeff_coe]
    exact h.2.2

theorem map_polynomial {P : Polynomial K} (h : e X = (P : PowerSeries K)) (f : Polynomial K) :
    e f = (f.comp P : Polynomial K) := by
  have k (b : K) : e (C b) = C b := by
    simpa only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply] using e.commutes b
  induction f using Polynomial.induction_on with
  | C a => rw [Polynomial.C_comp,Polynomial.coe_C,k]
  | add p q hp hq => simp only [Polynomial.add_comp,Polynomial.coe_add,map_add,hp,hq]
  | monomial n a _ => simp only [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.X_comp,
      Polynomial.C_comp,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C,
      map_mul,map_pow,k,h]

end
end EPI.Elliptic.Binary
