import EPI.AdjointAnnihilator

/-! Cayley–Bacharach estimate. Two coprime elements of the radical bound
the first nonzero moment. Apply the bound after cancelling a common curve. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

theorem first_moment [Infinite K] (nv : φ ≠ 0) (w : ZeroBelow φ n)
    (a : f ∈ radical φ) (b : g ∈ radical φ) (hf : f ≠ 0) (hg : g ≠ 0)
    (p : IsRelPrime f g) : n+1 < f.totalDegree + g.totalDegree := by
  by_contra! z
  apply nv
  apply LinearMap.ext
  intro x
  obtain ⟨y,e,r⟩ := coprime (radical φ) hf hg p (positive φ nv a hf) (positive φ nv b hg)
    z a b x
  have t := vanishes φ r
  rw [map_sub,w y e,sub_zero] at t
  exact t

theorem residual_below (w : ZeroBelow φ n) (u : R K) : ZeroBelow (residual φ u) (n-u.totalDegree) := by
  intro v a
  by_cases z : u = 0
  · simp [z,residual]
  exact w _ ((factor_cut z).mpr a)

theorem common_factor [Infinite K] (w : ZeroBelow φ n)
    (a : f ∈ radical φ) (b : g ∈ radical φ) (hf : f ≠ 0) (hg : g ≠ 0)
    (d : f.totalDegree + g.totalDegree ≤ n+1) :
    ∃ t ∈ radical φ, t ∣ f ∧ t ∣ g := by
  obtain ⟨t,u,v,rfl,rfl,e⟩ := cancel_pair (g:=g) hf
  refine ⟨t,?_,dvd_mul_right ..,dvd_mul_right ..⟩
  by_contra z
  have j := first_moment _ (residual_nonzero φ z) (residual_below φ w t)
    ((residual_mem φ).mpr a) ((residual_mem φ).mpr b)
    (right_ne_zero_of_mul hf) (right_ne_zero_of_mul hg) e
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at d
  omega

end
end EPI.Adjoint
