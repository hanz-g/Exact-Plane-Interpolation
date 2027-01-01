import EPI.AdjointObstruction

/-! The numerical contradiction for a big adjoint. Work entirely over
natural numbers and keep both the Cauchy and intersection bounds. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {n x D L C E σ : ℕ}

theorem quarter (e : L+E ≤ C) (a : C^2 ≤ σ*E) : 4*L ≤ σ := by
  have r : 4*C ≤ σ+4*E := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    nlinarith [two_mul_le_add_sq σ (4*E)]
  omega

theorem square_gap (e : n ≤ x) (h : E ≤ n^2) :
    (n+x)^2 * E ≤ (n*x+E)^2 := by
  have t : E ≤ x^2 := h.trans (Nat.pow_le_pow_left e 2)
  have l := Nat.mul_le_mul_right (x^2-E) h
  have s : x^2-E+E = x^2 := Nat.sub_add_cancel t
  nlinarith only [l,congrArg (fun v => n^2*v) s,congrArg (fun v => E*v) s]

theorem incompatible (p : 1 ≤ n) (s : 2*n ≤ D) (v : σ < D^2)
    (h : n*(D-n) ≤ L) (u : L+E ≤ C) (c : C^2 ≤ σ*E) (a : C^2 ≤ σ*n^2) :
    False := by
  have t : D = n + (D-n) := by omega
  by_cases z : n^2 ≤ E
  · have l : D*n ≤ C := by
      have q := Nat.add_le_add h z
      rw [show n*(D-n)+n^2 = D*n by nlinarith [congrArg (fun y => n*y) t]] at q
      exact q.trans u
    have y := Nat.pow_le_pow_left l 2
    rw [mul_pow] at y
    exact (Nat.mul_lt_mul_of_pos_right v (pow_pos p 2)).not_ge (y.trans a)
  have b : n * (D-n) + E ≤ C := (Nat.add_le_add_right h _).trans u
  have j := (square_gap (show n ≤ D-n by omega) (by omega : E ≤ n^2)).trans
    (Nat.pow_le_pow_left b 2)
  rw [← t] at j
  have k : 0 < E := by
    by_contra! r
    have m := Nat.mul_pos p (show 0 < D-n by omega)
    rw [show E = 0 by omega,mul_zero] at c
    nlinarith
  exact (Nat.mul_lt_mul_of_pos_right v k).not_ge (j.trans c)

end
end EPI.Adjoint
