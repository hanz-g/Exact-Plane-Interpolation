import EPI.AdjointOrdinary

/-! Exact count for two adjacent halves of one order. The upper cap may
exceed the smaller half by one because the triangular length at −1 is zero. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

def cap (v m : ℕ) := min v ((m+1)/2)

theorem half_area (a e : ℕ) (x : e ≤ a + 1) :
    2 * tri a + e^2 = 2 * tri (a-e) + (2*a+1)*e := by
  rw [tri_double,tri_double]
  rcases Nat.eq_or_lt_of_le x with rfl|t
  · rw [show a-(a+1) = 0 by omega]
    ring
  have h : a-e+e=a := by omega
  nlinarith only [congrArg (fun y : ℕ => y*(y+1)) h,
    congrArg (fun y : ℕ => e*y) h]

theorem halves (a b v : ℕ) (x : a ≤ b+1) (y : b ≤ a+1) :
    tri a + tri b + (cap v (a+b))^2 =
      tri (a-v) + tri (b-v) + (a+b+1)*cap v (a+b) := by
  unfold cap
  set e := min v ((a+b+1)/2)
  have w := half_area a e (by omega)
  have r := half_area b e (by omega)
  rw [show a-e = a-v by omega] at w
  rw [show b-e = b-v by omega] at r
  nlinarith

end
end EPI.Adjoint
