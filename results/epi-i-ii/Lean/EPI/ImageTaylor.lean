import EPI.ImageQuadratic

/-! The polar form is twice the degree-two coefficient of the actual restriction to a line. No differentiability assumptions are needed. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {n : ℕ}

def onRay (P u : Fin n → K) : H n K →ₐ[K] Polynomial K :=
  aeval fun i => Polynomial.C (P i) + Polynomial.C (u i)*Polynomial.X

theorem ray_X (P u : Fin n → K) (i : Fin n) :
    onRay P u (X i) = Polynomial.C (P i) + Polynomial.C (u i)*Polynomial.X := aeval_X _ _

theorem polar_add (P u v : Fin n → K) (f g : H n K) :
    polar P u v (f+g) = polar P u v f + polar P u v g := by
  simp only [polar,direction,map_add,mul_add,sum_add_distrib,diff_add]

theorem polar_X (P u v : Fin n → K) (i : Fin n) : polar P u v (X i) = 0 := by
  have z : direction u (X i) = C (u i) := by
    simp only [direction,pderiv_X,Pi.single_apply]
    simp [mul_ite]
  simp [polar,z,diff]

theorem taylor (P u : Fin n → K) (f : H n K) :
    (onRay P u f).coeff 0 = eval P f ∧
    (onRay P u f).coeff 1 = diff P f u ∧
    2 * (onRay P u f).coeff 2 = polar P u u f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have e : onRay P u (C c) = Polynomial.C c := aeval_C _ _
    simp [e,diff,polar,direction]
  | add f g a b =>
    rw [map_add,map_add,diff_add,polar_add]
    simp only [Polynomial.coeff_add,mul_add,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,and_self]
  | mul_X f i a =>
    rw [map_mul,ray_X,mul_add,← mul_assoc _ (Polynomial.C (u i)) Polynomial.X,
      map_mul,eval_X,diff_mul,polar_mul,polar_X,diff_x,eval_X]
    have b (p : Polynomial K) : (p*Polynomial.X).coeff 1 = p.coeff 0 :=
      Polynomial.coeff_mul_X p 0
    have c (p : Polynomial K) : (p*Polynomial.X).coeff 2 = p.coeff 1 :=
      Polynomial.coeff_mul_X p 1
    simp only [Polynomial.coeff_add,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_zero,
      b,c,a.1,a.2.1]
    rw [← a.2.2]
    constructor
    · ring
    constructor <;> ring

end
end EPI.Incidence.Image
