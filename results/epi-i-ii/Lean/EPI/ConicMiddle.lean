import EPI.ConicSeed

/-! Homogeneous inputs with both exponents positive lift by multiplying
by the conic with symbol XY. The singular order is unchanged. -/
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

theorem base_lifts (j : ℕ) (hj : j ≤ degree e 0) :
    ∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e 0
      (s.scaled 0 j t) (s.base j t) := by
  simpa [scaled,mono] using (s.at_base j hj).2

theorem good_base (j : ℕ) (hj : j ≤ degree e 0) : s.Good 0 j :=
  ⟨s.base j, (s.at_base j hj).1, s.base_lifts j hj, fun h => False.elim (by omega)⟩

theorem scaled_zero (h : j < m) : s.scaled m j 0 = 0 := by
  rw [scaled,delta_zero,zero_pow (by omega : m-j ≠ 0),zero_mul]

theorem middle (h : j ≤ degree e m) (t : K) :
    s.A * s.scaled m j t = s.scaled (m+1) (j+1) t := by
  unfold A scaled mono
  rw [degree_succ,show degree e m+2-(j+1) = degree e m-j+1 by omega,
    Nat.add_sub_add_right,pow_succ (s.Y),pow_succ (s.X)]
  ring

theorem middle_limit (h : j < m) :
    s.A * s.limit m j = s.limit (m+1) (j+1) := by
  unfold A limit
  rw [degree_succ,show degree e m+2-4-(j+1) = degree e m-4-j+1 by unfold degree;omega,
    pow_succ (s.Y),pow_succ (s.X)]
  ring

theorem good_middle (hj : j ≤ degree e m) (g : s.Good m j) :
    s.Good (m+1) (j+1) := by
  obtain ⟨y,hy,ly,ey⟩ := g
  refine ⟨fun t => s.A*y t+s.L t*s.scaled m j t,
    ((Family.fixed _).mul hy).add (s.left.mul (s.scaled_regular _ _)),?_,?_⟩
  · filter_upwards [s.first,ly] with t ht et
    rw [← s.middle hj]
    exact et.extend ht
  · intro h
    have a : j < m := by omega
    dsimp only
    rw [ey a,s.scaled_zero a,mul_zero,add_zero,s.middle_limit a]

end Seed

end
end EPI.Quartet.Conic
