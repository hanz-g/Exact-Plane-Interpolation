import EPI.AdjointPieces

/-! Any quotient annihilating a coprime pair is spanned by polynomials of
degree at most the sum of the two degrees minus two. No transversality at
infinity is needed. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (A : Ideal (R K))

theorem stable [Infinite K] (hf : f ≠ 0) (hg : g ≠ 0) (h : IsRelPrime f g)
    (i : 1 ≤ f.totalDegree) (j : 1 ≤ g.totalDegree)
    (x : f.totalDegree+g.totalDegree ≤ n+1)
    (a : f ∈ A) (b : g ∈ A) (w : n ≤ k) : piece A n = piece A k := by
  induction k, w using Nat.le_induction with
  | base => rfl
  | succ k t ih =>
    obtain ⟨_,_,c⟩ := spans hf hg h i j (n:=k) (by omega)
    exact ih.trans (stabilize A a b c)

theorem coprime [Infinite K] (hf : f ≠ 0) (hg : g ≠ 0) (h : IsRelPrime f g)
    (i : 1 ≤ f.totalDegree) (j : 1 ≤ g.totalDegree)
    (x : f.totalDegree+g.totalDegree ≤ n+1)
    (a : f ∈ A) (b : g ∈ A) (u : R K) :
    ∃ v ∈ cut K n, u-v ∈ A := by
  have y : proj A u ∈ piece A (n+u.totalDegree+1) :=
    (mem_piece A).mpr ⟨u,mem_cut.mpr (.inr (by omega)),rfl⟩
  rw [← stable A hf hg h i j x a b (by omega : n ≤ n+u.totalDegree+1)] at y
  obtain ⟨v,r,t⟩ := (mem_piece A).mp y
  exact ⟨v,r,Ideal.Quotient.eq.mp t.symm⟩

end
end EPI.Adjoint
