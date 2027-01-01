import EPI.ConicAssociate

/-! Restore all three forced factors. The incidence and multiplicity
checks are carried out in the four affine marked ideals. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

theorem order_product {a : K × K} {m n i : ℕ} (e : i = m+n)
    (u : f ∈ markedIdeal a ^ m) (w : g ∈ markedIdeal a ^ n) :
    f*g ∈ markedIdeal a ^ i := by
  rw [e,pow_add]
  exact Ideal.mul_mem_mul u w

theorem restore (v : Diagram) (u : Marks a b c d v.core.first v.core.b v.core.b v.core.last f) :
    Marks a b c d v.x v.y v.z v.t (affine v a b c d 0 * f) := by
  have e (a b : K × K) (m : ℕ) := Ideal.pow_mem_pow (eqn_mem a b) m
  have g (a b : K × K) (m : ℕ) := Ideal.pow_mem_pow (eqn_mem_right a b) m
  rw [affine_prod]
  simp only [Nat.sub_zero,Diagram.edge,Diagram.x,Diagram.y,Diagram.z,Diagram.t]
  split
  · constructor
    · exact order_product (by omega) (e _ _ _)
        (order_product rfl (e _ _ _) (order_product rfl (e _ _ _) u.one))
    · rw [add_zero]
      exact order_product (by omega) (g _ _ _)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ u.two))
    · rw [add_zero]
      exact Ideal.mul_mem_left _ _ (order_product (by omega) (g _ _ _)
        (Ideal.mul_mem_left _ _ u.three))
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (order_product (by omega) (g _ _ _) u.four))
  · constructor
    · rw [add_zero]
      exact order_product (by omega) (e _ _ _)
        (order_product rfl (e _ _ _) (Ideal.mul_mem_left _ _ u.one))
    · exact order_product (by omega) (g _ _ _)
        (Ideal.mul_mem_left _ _ (order_product rfl (e _ _ _) u.two))
    · exact Ideal.mul_mem_left _ _ (order_product (by omega) (g _ _ _)
        (order_product rfl (g _ _ _) u.three))
    · rw [add_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ u.four))

end
end EPI.Quartet.Conic
