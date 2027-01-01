import EPI.AdjointPencil

/-! The complete intersection length is the stable codimension in the
spaces of homogenized polynomials, even when the curves meet at infinity. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

theorem difference (i j n : ℕ) (x : 1 ≤ i) (y : 1 ≤ j)
    (e : i+j ≤ n+1) :
    tri (n-i) + tri (n-j) + i*j = tri n + tri (n-(i+j)) := by
  rcases Nat.eq_or_lt_of_le e with h|h
  · rw [show n-(i+j) = 0 by omega,show n-i = j-1 by omega,show n-j = i-1 by omega,
      show tri 0 = 0 by rfl]
    have z : (j-1+1) = j := by omega
    have w : (i-1+1) = i := by omega
    rw [add_zero]
    have a := tri_double (j-1)
    have b := tri_double (i-1)
    have c := tri_double n
    rw [z] at a
    rw [w] at b
    nlinarith
  · have a := tri_double (n-i)
    have b := tri_double (n-j)
    have c := tri_double n
    have d := tri_double (n-(i+j))
    have A : n-i = j + (n-(i+j)) := by omega
    have B : n-j = i + (n-(i+j)) := by omega
    have C : n = i+j + (n-(i+j)) := by omega
    rw [A] at a ⊢
    rw [B] at b ⊢
    nlinarith [congrArg (fun z : ℕ => z*(z+1)) C]

theorem pair_size (a : f ≠ 0) (b : g ≠ 0) (e : IsRelPrime f g)
    (i : 1 ≤ f.totalDegree) (j : 1 ≤ g.totalDegree)
    (t : f.totalDegree+g.totalDegree ≤ n+1) :
    finrank K (pair f g n) + f.totalDegree*g.totalDegree = tri n := by
  have x := difference _ _ _ i j t
  have y := count_pair a b e n
  omega

end
end EPI.Adjoint
