import EPI.AdjointDual

/-! Lower bound from complementary cutoffs in the duality pairing. At the
middle index the odd and even cases differ by one. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

theorem complementary [Module.Finite K (AlgebraOf φ)] (w : ZeroBelow φ n) (e : k+m ≤ n+1) :
    finrank K (piece (radical φ) k) + finrank K (piece (radical φ) m) ≤
      colength (radical φ) := by
  apply orthogonal φ (cut K k) (cut K m)
  intro u a v b
  apply w
  rcases mem_cut.mp a with rfl|h
  · simp
  rcases mem_cut.mp b with rfl|j
  · simp
  exact mem_cut.mpr (.inr (lt_of_le_of_lt (totalDegree_mul ..) (by omega)))

theorem middle [Module.Finite K (AlgebraOf φ)] (w : ZeroBelow φ (d+1))
    (h : Minimal φ f) (e : d+3 < 2*f.totalDegree) :
    (d+3)^2 ≤ 4*colength (radical φ) := by
  obtain ⟨t,r⟩ : ∃ t : ℕ, d+3 = t+t ∨ d+3 = t+t+1 := ⟨(d+3)/2,by omega⟩
  rcases r with r|r
  · have u := complementary φ w (k:=t) (m:=t-1) (by omega)
    rw [minimal_full φ h (by omega : t ≤ _),minimal_full φ h (by omega : t-1 ≤ _)] at u
    rw [r]
    have a := tri_double t
    have b := tri_double (t-1)
    rw [show t-1+1 = t by omega] at b
    nlinarith [congrArg (fun x : ℕ => x*t) (show t-1+1 = t by omega)]
  · have u := complementary φ w (k:=t+1) (m:=t-1) (by omega)
    rw [minimal_full φ h (by omega : t+1 ≤ _),minimal_full φ h (by omega : t-1 ≤ _)] at u
    rw [r]
    have a := tri_double (t+1)
    have b := tri_double (t-1)
    rw [show t-1+1 = t by omega] at b
    nlinarith [congrArg (fun x : ℕ => x*t) (show t-1+1 = t by omega)]

end
end EPI.Adjoint
