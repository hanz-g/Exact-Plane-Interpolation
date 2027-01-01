import BiranIIOriginalMovingUniformEstimate
import BiranIIAdjacent

namespace BiranII.OriginalMovingUniformEstimate.Literal
set_option autoImplicit false
noncomputable section

/-- Literal form with actual natural moving degree and section rank,
bound by the verified plane triangular dimension. -/
theorem literal_original_moving_uniform_estimate
    (C S N κmin κmax : ℝ)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hN : 0 ≤ N)
    (hκmin : 0 < κmin) (hκmax : 0 ≤ κmax)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧
      ∀ (R Q K s κ : ℝ) (d H : ℕ), T ≤ R →
        (d : ℝ) ≤ R+C → H ≤ BiranII.tri (d+1) →
        0 ≤ Q → Q ≤ 2*(d : ℝ)*s → 0 ≤ s → s ≤ S →
        κmin ≤ κ → κ ≤ κmax →
        (K-κ*(d : ℝ))^2 ≤ 2*N*(d : ℝ)*s →
        (0 < K → (H : ℝ) ≤ 1 + max (Real.sqrt Q + Q/2) (K/2)) →
        (H : ℝ)/R ≤ max s (κ/2)+ε := by
  obtain ⟨T,hT,h⟩ := BiranII.OriginalMovingUniformEstimate.original_moving_uniform_estimate
    C S N κmin κmax hC hS hN hκmin hκmax ε hε
  refine ⟨T,hT,?_⟩
  intro R Q K s κ d H hR hdR hH hQ hQupper hs hsS hκ hκ' hErr hMove
  have hTri : 2*(BiranII.tri (d+1) : ℝ) = ((d : ℝ)+1)*((d : ℝ)+2) := by
    exact_mod_cast (BiranII.tri_double (d+1))
  have hBound : (H : ℝ) ≤ ((d : ℝ)+2)^2 := by
    have hHN : (H : ℝ) ≤ (BiranII.tri (d+1) : ℝ) := by exact_mod_cast hH
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith only [hTri,hHN,hd,sq_nonneg (d : ℝ)]
  exact h R d H Q K s κ hR (Nat.cast_nonneg d) hdR hBound hQ hQupper hs hsS hκ hκ' hErr hMove
end
end BiranII.OriginalMovingUniformEstimate.Literal
