import EPI.ForwardInitial
import EPI.SexticSystem

/-! Pulling a homogeneous polynomial along the forward arc computes J
before the denominators. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H P : ℕ} {a : Contact → K}

theorem initial_homogeneous {x y : Plane K} {u v : K[X]} {b : K}
    (hx : Initial 2 u x) (hy : Initial 2 v y) (w : Col H P → K) :
    Initial (2*H) (homogeneous w (C.comp (evalRingHom (b^2))) u v)
      (homogeneous w (atBase b) x y) := by
  rw [homogeneous,homogeneous]
  apply Initial.sum
  intro i _
  have g := Initial.at_zero (at_zero b (C (w i)))
  have e := ((g.mul (hx.pow (H-i.1.val))).mul (hy.pow i.1.val)).mul
    ((Initial.at_zero (at_zero b X)).pow i.2.val)
  rw [show 0+2*(H-i.1.val)+2*i.1.val+0*i.2.val = 2*H by omega] at e
  exact e

theorem J_smul (a B : Contact → K) (w : Col H P → K) (e : Contact) :
    J a B (scale a) w e = C (B e) * J a (fun _ => 1) (scale a) w e := by
  rw [J,J,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one,← mul_assoc,← map_mul,mul_comm (B e)]

theorem unnormalized (a : Contact → K) (w : Col H P → K) (e : Contact) :
    homogeneous w (C.comp (evalRingHom (a e ^ 2))) (unitPlus a e) (unitMinus a e) =
      C ((tangent a e ^ 2)^H) * J a (fun _ => 1) (scale a) w e := by
  rw [homogeneous,J,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [unitPlus,unitMinus,RingHom.comp_apply,coe_evalRingHom,eval_X,eval_C,weight,
    binary,mul_comp,pow_comp,add_comp,sub_comp,X_comp,one_comp,map_mul,map_pow,pow_add,
    pow_mul,mul_pow,mul_one]
  have h : ((C (tangent a e))^2)^H = ((C (tangent a e))^2)^(H-i.1.val) *
      ((C (tangent a e))^2)^i.1.val := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [h]
  ring

theorem forward_initial [CharZero K] (h : Regular a) (w : Col H P → K) (e : Contact) :
    Initial (2*H) (C ((tangent a e ^ 2)^H) * J a (fun _ => 1) (scale a) w e)
      (arc (a e) (forward a w)) := by
  rw [arc_forward,← unnormalized]
  exact initial_homogeneous (S₀_initial h e) (S₁_initial h e) w

end
end EPI.Roster.Transform
