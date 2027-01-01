import EPI.PeriodRow
import EPI.PeriodGrowth

/-! Normalize the two possible signs by choosing d equal to either u^(2j) or its negative. Its square is independent of this choice. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
variable {j n k A : ℕ} {u : ℂ}

theorem Row.approx (h : Row u j A) (p : 1 ≤ ‖u‖) :
    ∃ d : ℂ, d^2 = u^(4*j) ∧ ‖d‖ = ‖u‖^(2*j) ∧ ‖d-(A:ℂ)*(xi u)^2‖ ≤ 3 := by
  have t : ‖u⁻¹^(2*j)‖ ≤ 1 := by
    rw [norm_pow,norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p)
  have a : ‖(2:ℂ)‖ = 2 := by norm_num
  unfold Row Test at h
  rw [← pow_mul,← pow_mul] at h
  have v : (u^(2*j))^2 = u^(4*j) := by rw [← pow_mul,show 2*j*2=4*j by omega]
  rcases h with h|h
  · refine ⟨u^(2*j),v,norm_pow _ _,?_⟩
    rw [xi,← h,show u^(2*j)-(2+(u^(2*j)+u⁻¹^(2*j))) = -(2+u⁻¹^(2*j)) by ring,norm_neg]
    exact (norm_add_le _ _).trans (by linarith only [a,t])
  refine ⟨-u^(2*j),by rw [neg_sq,v],by rw [norm_neg,norm_pow],?_⟩
  rw [xi,← h,show -u^(2*j)-(2-(u^(2*j)+u⁻¹^(2*j))) = u⁻¹^(2*j)-2 by ring]
  exact (norm_sub_le _ _).trans (by linarith only [a,t])

theorem xi_le (u : ℂ) (p : 1 ≤ ‖u‖) : ‖xi u‖ ≤ ‖u‖^2+1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_pow,norm_inv]
  exact add_le_add le_rfl (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p))

theorem Row.growth (h : Row u j A) (p : 1 ≤ ‖u‖) :
    ‖u‖^(2*j) ≤ 3+(A:ℝ)*‖xi u‖^2 := by
  obtain ⟨d,_,v,f⟩ := h.approx p
  have g := (norm_sub_norm_le d ((A:ℂ)*(xi u)^2)).trans f
  rw [v,norm_mul,Complex.norm_natCast,norm_pow] at g
  linarith only [g]

theorem coefficient (v : n ≤ 10*j) (w : 4*A ≤ (n+1)^2) (l : 3 ≤ j) :
    3+4*(A:ℝ) ≤ (11*(j:ℝ))^2 := by
  have h : (4:ℝ)*A ≤ (10*j+1:ℝ)^2 := by
    exact_mod_cast w.trans (Nat.pow_le_pow_left (Nat.add_le_add_right v 1) 2)
  have t : (3:ℝ) ≤ j := by exact_mod_cast l
  nlinarith only [h,t]

end
end EPI.Period
