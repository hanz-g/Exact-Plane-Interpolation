import EPI.ImageTangentQuartics

/-! The mixed second derivative as the polar form of the quadratic Taylor coefficient. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {n : ℕ}

def direction (u : Fin n → K) (f : H n K) : H n K := ∑ i, C (u i)*pderiv i f

theorem direction_at (P U : Fin n → K) (f : H n K) :
    eval P (direction U f) = diff P f U := by simp [direction,diff]

theorem direction_sub (u : Fin n → K) (f g : H n K) :
    direction u (f-g) = direction u f - direction u g := by
  simp [direction,mul_sub,sum_sub_distrib]

theorem direction_mul (u : Fin n → K) (f g : H n K) :
    direction u (f*g) = f * direction u g + g * direction u f := by
  simp only [direction,pderiv_mul,mul_add,sum_add_distrib,mul_sum]
  rw [add_comm (∑ i, C _ * _)]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

def polar (P U V : Fin n → K) (f : H n K) : K := diff P (direction U f) V

theorem diff_add (P U : Fin n → K) (f g : H n K) :
    diff P (f+g) U = diff P f U + diff P g U := by
  simp [diff,mul_add,sum_add_distrib]

theorem polar_sub (P U V : Fin n → K) (f g : H n K) :
    polar P U V (f-g) = polar P U V f - polar P U V g := by
  rw [polar,direction_sub,diff_sub]; rfl

theorem polar_mul (P U V : Fin n → K) (f g : H n K) :
    polar P U V (f*g) = eval P f * polar P U V g + eval P g * polar P U V f +
      diff P f U * diff P g V + diff P f V * diff P g U := by
  simp only [polar,direction_mul,diff_add,diff_mul,direction_at]
  ring

theorem polar_scale (P U V : Fin n → K) {d : ℕ} {f : H n K}
    (h : f.IsHomogeneous d) (c : K) :
    polar (c • P) U V f = c^(d-1-1)*polar P U V f := by
  have b : (direction U f).IsHomogeneous (d-1) :=
    IsHomogeneous.sum _ (fun i => C (U i)*pderiv i f) _ (fun i _ => h.pderiv.C_mul _)
  simp only [polar,diff,LinearMap.coe_mk,AddHom.coe_mk,b.pderiv.eval_smul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end EPI.Incidence.Image
