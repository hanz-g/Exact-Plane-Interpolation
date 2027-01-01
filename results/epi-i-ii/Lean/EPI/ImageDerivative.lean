import EPI.ImageProjective
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Differentiating a form on the affine cone. The tangent functional uses precisely the polynomial partial derivatives. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {n d : ℕ} {f : H n K}

def diff (a : Fin n → K) (p : H n K) : (Fin n → K) →ₗ[K] K where
  toFun v := ∑ i, v i * eval a (pderiv i p)
  map_add' v w := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c v := by simp [mul_sum,mul_assoc]

theorem diff_euler {p : H n K} (b : p.IsHomogeneous d) (a : Fin n → K) :
    diff a p a = (d : K)*eval a p := by
  have h := congrArg (eval a) b.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,map_natCast,nsmul_eq_mul] at h
  exact h

theorem diff_mul (a u : Fin n → K) (p q : H n K) :
    diff a (p*q) u = eval a p*diff a q u + eval a q*diff a p u := by
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,pderiv_mul,map_add,map_mul,
    mul_add,mul_sum,sum_add_distrib]
  rw [add_comm (∑ i, u i * _)]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem diff_x (a u : Fin n → K) (j : Fin n) :
    diff a (X j) u = u j := by
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,pderiv_X,Pi.single_apply]
  simp [apply_ite (eval a),mul_ite]

theorem aeval_jet (a v : Fin n → K) (p : H n K) :
    aeval (vary a v) p = jet (eval a p) (diff a p v) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have b : diff a (C c) v = 0 := by simp [diff]
    rw [b,aeval_C,eval_C]
    rfl
  | add p q b c =>
    have l : diff a (p+q) v = diff a p v + diff a q v := by
      simp [diff,mul_add,sum_add_distrib]
    rw [l,map_add,b,c,map_add]
    rfl
  | mul_X p j b =>
    rw [diff_mul,diff_x,map_mul,b,aeval_X,map_mul,eval_X]
    exact jet_mul _ _ _ _

theorem diff_zero {a : Fin n → K} (h : ∀ i, eval a (pderiv i f) = 0) :
    diff a f = 0 := by
  ext v
  simp [diff,h]

theorem diff_at_basis (a : Fin n → K) (p : H n K) (i : Fin n) :
    diff a p (Pi.single i 1) = eval a (pderiv i p) := by
  simp [diff,Pi.single_apply,ite_mul]

end
end EPI.Incidence.Image
