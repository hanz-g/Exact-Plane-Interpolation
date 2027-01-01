import EPI.ConicMiddle

/-! At the pure Y end eliminate the X² term with the conic XY.
The result lifts δ^(m+1) Y^(h+2), so only the value at zero of
the scaled correction will enter the obstruction. -/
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

def factor (m : ℕ) (t : K) := s.delta t^(m-(m-1))

theorem factor_regular (m : ℕ) : Family (s.factor m) :=
  s.delta_regular.pow _

theorem eliminate (m : ℕ) (t : K) :
    s.B t*s.scaled m 0 t - s.factor m t*(s.A*s.scaled m 1 t) =
    s.scaled (m+1) 0 t := by
  have h : (s.delta t)^(m-(m-1)) * (s.delta t)^(m-1) = (s.delta t)^m := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have q : degree e m = degree e m-1+1 := by unfold degree;omega
  unfold B A scaled mono factor
  simp only [degree_succ,Nat.sub_zero,pow_zero,pow_one]
  rw [pow_add s.Y,pow_succ (s.delta t) m]
  conv_rhs => rw [q,pow_succ s.Y]
  conv_lhs => lhs; rw [q,pow_succ s.Y]
  linear_combination -s.X^2*s.Y^(degree e m-1+1)*h

def correction (m : ℕ) (y z : K → R K) (t : K) :=
  s.B t*y t+s.M t*s.scaled m 0 t - s.factor m t*(s.A*z t+s.L t*s.scaled m 1 t)

theorem correct_regular (m : ℕ) {y z : K → R K} (a : Family y) (b : Family z) :
    Family (s.correction m y z) :=
  ((s.B_regular.mul a).add (s.right.mul (s.scaled_regular _ _))).sub
    ((s.factor_regular m).mul (((Family.fixed _).mul b).add (s.left.mul (s.scaled_regular _ _))))

theorem correct_lift {y z : K → R K}
    (a : ∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e m (s.scaled m 0 t) (y t))
    (b : ∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e m (s.scaled m 1 t) (z t)) :
    ∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e (m+1)
      (s.scaled (m+1) 0 t) (s.correction m y z t) := by
  filter_upwards [a,b,s.first,s.second] with t ay bz h k
  have v := (bz.extend h).smul ((t*s.unit t)^(m-(m-1)))
  simp only [smul_eq_C_mul,map_pow] at v
  rw [← s.eliminate]
  exact (ay.extend k).sub v

end Seed

end
end EPI.Quartet.Conic
