import EPIEllipticFiniteRunResonance
import EPIEllipticLimitDeterminant

/-! I §10.3: the original limiting matrix has no kernel when the two
singleton multipliers and the explicitly bounded double-run resonance
are excluded. This uses the actual Second/reflected columns, not the
loose endpoint-system domination lemma. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ}
variable {p : Fin (n+1) → K[X]}

theorem Kills.actual_finite_zero (a : Kills N l Λ ξ p)
    (b : Balanced n h l) (e : 2*N = n+h) (hΛ : Λ ≠ 0)
    (h1 : Λ^2 ≠ 1) (h2 : Λ^2 ≠ -1)
    (hc : ∀ A : ℕ, n ≤ A → 4*A ≤ (n+1)^2 →
      ¬(2+(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2 ∨
        2-(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2)) : p = 0 := by
  apply a.zero b
  funext i
  change value N l ξ p i = 0
  by_contra hf
  have t : Tied N l i := by
    by_contra ht
    exact hf (ite_eq_right ht)
  by_cases s : Second N l i
  · obtain ⟨A,hA,hU,eq⟩ := a.actual_double_run_resonance b e hΛ s t (Or.inr hf)
    exact hc A hA hU eq
  by_cases s' : Second N l i.rev
  · let j := (prev i.rev).rev
    have r : Second N l j ∧ prev j = i.rev.rev := b.actual_reflected_second e s'
    have hprev : prev j = i := r.2.trans (Fin.rev_rev i)
    have tp : Tied N l (prev j) := by rw [hprev]; exact t
    have tj := r.1.same.mp tp
    have hnon : value N l ξ p (prev j) ≠ 0 := by rw [hprev]; exact hf
    obtain ⟨A,hA,hU,eq⟩ := a.actual_double_run_resonance b e hΛ r.1 tj (Or.inl hnon)
    exact hc A hA hU eq
  rcases a.actual_singleton_square b e t s s' hf with eq|eq
  · exact h1 eq
  · exact h2 eq

theorem actual_limit_injective_finite
    (b : Balanced n h l) (e : 2*N = n+h) (hΛ : Λ ≠ 0)
    (h1 : Λ^2 ≠ 1) (h2 : Λ^2 ≠ -1)
    (hc : ∀ A : ℕ, n ≤ A → 4*A ≤ (n+1)^2 →
      ¬(2+(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2 ∨
        2-(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2)) :
    Function.Injective (limitMap n N l Λ ξ) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x g
  exact encode_zero ((kills_of_evaluate b e hΛ (encode_small b x) g).actual_finite_zero
    b e hΛ h1 h2 hc)

theorem actual_limiting_det_finite
    (b : Balanced n h l) (e : 2*N = n+h) (hΛ : Λ ≠ 0)
    (h1 : Λ^2 ≠ 1) (h2 : Λ^2 ≠ -1)
    (hc : ∀ A : ℕ, n ≤ A → 4*A ≤ (n+1)^2 →
      ¬(2+(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2 ∨
        2-(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2)) :
    (limiting n N l Λ ξ).det ≠ 0 := by
  rw [limiting,Matrix.det_transpose,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro x y w
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at w
  exact actual_limit_injective_finite b e hΛ h1 h2 hc w

end
end EPI.Elliptic
