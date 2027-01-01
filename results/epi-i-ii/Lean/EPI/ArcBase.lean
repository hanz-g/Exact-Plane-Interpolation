import EPI.BranchRegular

/-! Low-order terms at a and -a. The determinant has order exactly one
on each of the two arcs through a simple root fiber. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]

theorem y_zero (b : K) : (yArc b).eval 0 = C b := by simp [yArc]

theorem z_zero (b : K) : (zArc b).eval 0 = C (b^2) := by
  simp [zArc,bump,y_zero]

theorem z_deriv_zero (b : K) : (derivative (zArc b)).eval 0 = C (2*b) := by
  unfold zArc yArc bump
  simp [derivative_pow,derivative_mul,map_ofNat]

theorem at_zero (b : K) (p : K[X]) : (atBase b p).eval 0 = C (p.eval (b^2)) := by
  rw [base_apply,eval_comp,z_zero,lift_at]

theorem at_deriv_zero (b : K) (p : K[X]) :
    (derivative (atBase b p)).eval 0 = C (2*b*(derivative p).eval (b^2)) := by
  rw [base_apply,derivative_comp,eval_mul,z_deriv_zero,eval_comp,z_zero,
    zMap,coe_mapRingHom,derivative_map,eval_map_apply,← map_mul]

theorem first_initial {S : Type*} [CommRing S] {p : S[X]} {c : S}
    (hz : p.eval 0 = 0) (hc : (derivative p).eval 0 = c) : Initial 1 c p := by
  constructor
  · rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,hz]
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,zero_add,zero_add,mul_one] at hc
  exact hc

theorem y_initial (b : K) : Initial 0 (C b) (yArc b) := Initial.at_zero (y_zero b)

theorem bump_initial : Initial 2 (X : K[X]) (bump K) := by
  rw [bump,mul_comm]
  exact Initial.of_quotient rfl (eval_C)

variable (a : Contact → K) (e : Contact)

theorem delta_initial :
    Initial 1 (C (tangent a e * den a e)) (atBase (a e) (delta a)) := by
  apply first_initial
  · rw [at_zero,at_square,map_zero]
  rw [at_deriv_zero,delta_deriv]

theorem delta_opposite :
    Initial 1 (-C (tangent a e * den a e)) (atBase (-a e) (delta a)) := by
  apply first_initial
  · rw [at_zero,neg_sq,at_square,map_zero]
  rw [at_deriv_zero,neg_sq,mul_neg,neg_mul,delta_deriv,map_neg]

def S₀ (b : K) := s₀ a (atBase b) 1 (yArc b)
def S₁ (b : K) := s₁ a (atBase b) 1 (yArc b)
def R₀ (b : K) := r₀ a (atBase b) 1 (yArc b)
def R₁ (b : K) := r₁ a (atBase b) 1 (yArc b)

theorem S₀_R₀ (b : K) :
    S₀ a b * R₀ a b = atBase b (delta a)^2 + bump K * atBase b (oddPart a)^2 := by
  rw [← norm_at,base_X,zArc,S₀,R₀,s₀,r₀]
  ring

theorem S₁_eq (b : K) :
    S₁ a b = yArc b * S₀ a b + bump K * atBase b (oddPart a) := by
  rw [S₁,S₀,s₁,s₀,base_X,zArc]
  ring

theorem R₁_eq (b : K) :
    R₁ a b = yArc b * R₀ a b - bump K * atBase b (oddPart a) := by
  rw [R₁,R₀,r₁,r₀,base_X,zArc]
  ring

theorem R₀_initial : Initial 0 (C (den a e ^ 2)) (R₀ a (a e)) := by
  apply Initial.at_zero
  have h := (on_graph a (a e)).2.2.1
  rw [r₀,mul_one,coe_evalRingHom] at h
  rw [R₀,r₀,mul_one,eval_sub,eval_mul,at_zero,at_zero,y_zero,← map_mul,← map_sub,h]
  rfl

theorem S₀_opposite : Initial 0 (C (den a e ^ 2)) (S₀ a (-a e)) := by
  apply Initial.at_zero
  have h := (on_graph a (-a e)).1
  rw [s₀,mul_one,coe_evalRingHom] at h
  rw [S₀,s₀,mul_one,eval_add,eval_mul,at_zero,at_zero,y_zero,← map_mul,← map_add,h]
  rfl

theorem R_opposite (hn : den a e ≠ 0) :
    X^2 ∣ R₀ a (-a e) ∧ X^2 ∣ R₁ a (-a e) := by
  have hz : C (den a e ^ 2) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hn)
  have h : X^2 ∣ R₀ a (-a e) := by
    apply (S₀_opposite a e).cancel_order hz
    rw [zero_add,S₀_R₀]
    exact dvd_add ((delta_opposite a e).pow 2).dvd (dvd_mul_of_dvd_left bump_initial.dvd _)
  refine ⟨h,?_⟩
  rw [R₁_eq]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left bump_initial.dvd _)

end
end EPI.Roster.Transform
