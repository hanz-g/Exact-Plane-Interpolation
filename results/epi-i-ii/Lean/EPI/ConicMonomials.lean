import EPI.ConicLeading

/-! The pure X input is always regular. Combining both endpoints
and the middle monomials gives a scaled lift in every degree. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar
variable {e : ℕ}
namespace Seed
variable (s : Seed K e) {j : ℕ}

theorem far_end (m : ℕ) (t : K) :
    s.B t*s.scaled m (degree e m) t - s.delta t*(s.A*s.scaled m (degree e m-1) t) =
    s.scaled (m+1) (degree e (m+1)) t := by
  have h : m+1 ≤ degree e m := by unfold degree;omega
  simp only [B,A,scaled,mono,degree_succ,Nat.sub_self,
    Nat.sub_eq_zero_of_le (show m ≤ degree e m by omega),
    Nat.sub_eq_zero_of_le (show m ≤ degree e m-1 by omega),
    Nat.sub_eq_zero_of_le (show m+1 ≤ degree e m+2 by omega),
    show degree e m - (degree e m-1) = 1 by omega, pow_zero, pow_one]
  rw [pow_add s.X]
  have e : s.X^degree e m = s.X^(degree e m-1)*s.X := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e]
  ring

theorem regular_end (m : ℕ) (ih : ∀ j ≤ degree e m, s.Good m j) :
    s.Good (m+1) (degree e (m+1)) := by
  obtain ⟨y,u,h,_⟩ := ih _ le_rfl
  obtain ⟨z,v,k,_⟩ := ih (degree e m-1) (Nat.sub_le _ _)
  refine ⟨fun t => s.B t*y t+s.M t*s.scaled m (degree e m) t -
    s.delta t*(s.A*z t+s.L t*s.scaled m (degree e m-1) t),
    ((s.B_regular.mul u).add (s.right.mul (s.scaled_regular _ _))).sub
      (s.delta_regular.mul (((Family.fixed _).mul v).add (s.left.mul (s.scaled_regular _ _)))),
    ?_,fun h => False.elim (by unfold degree at h;omega)⟩
  filter_upwards [s.first,s.second,h,k] with t ht et a b
  have w := (b.extend ht).smul (t*s.unit t)
  simp only [smul_eq_C_mul] at w
  rw [← s.far_end]
  exact (a.extend et).sub w

theorem good (m : ℕ) : ∀ j ≤ degree e m, s.Good m j := by
  induction m with
  | zero => exact s.good_base
  | succ m ih =>
    intro j hj
    by_cases h : j = degree e (m+1)
    · subst j;exact s.regular_end m ih
    cases j with
    | zero => exact s.pure m ih
    | succ j =>
      rw [degree_succ] at hj h
      exact s.good_middle (by omega) (ih _ (by omega))

end Seed

end
end EPI.Quartet.Conic
