import EPI.EndpointEstimate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! II 10.2. Read the two integral witnesses as the exact real endpoint estimate. -/
namespace EPI.Endpoint
noncomputable section
open BiranII
set_option autoImplicit false
variable {H : ℕ → ℕ} {d L σ t p : ℕ}

theorem real_of_estimate (e : Estimate H L d σ t)
    (χ : ℤ) (hχ : χ + (L : ℤ) = (tri (d+1) : ℤ)) :
    2 * (H (d+1) : ℝ) - (χ : ℝ) ≤ ((t : ℝ) - Real.sqrt σ) / 2 := by
  obtain ⟨r,hr,h⟩ := e
  have s : Real.sqrt (σ : ℝ) ≤ (r : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hr⟩
  have u : 4 * (H (d+1) : ℝ) + 2 * L + r ≤ 2 * (tri (d+1) : ℝ) + t := by exact_mod_cast h
  have v : (χ : ℝ) + L = (tri (d+1) : ℝ) := by exact_mod_cast hχ
  linarith only [s,u,v]

theorem printed_estimate_from_tests (a : Tests H L σ t p) (h : Profile H)
    (x : Special H L d) (χ : ℤ) (hχ : χ + (L : ℤ) = (tri (d+1) : ℤ)) :
    2 * (H (d+1) : ℝ) - (χ : ℝ) ≤
      max ((t : ℝ)-Real.sqrt σ) (t+(p:ℝ)-Real.sqrt (↑(σ+2*t+p : ℕ) : ℝ))/2 ∧
    max ((t : ℝ)-Real.sqrt σ) (t+(p:ℝ)-Real.sqrt (↑(σ+2*t+p : ℕ) : ℝ))/2 ≤
      ((t : ℝ)+p-Real.sqrt σ)/2 := by
  constructor
  · rcases a.either_bound h x with e|e
    · exact (real_of_estimate e χ hχ).trans (div_le_div_of_nonneg_right
        (le_max_left _ _) (by norm_num))
    · have r := real_of_estimate e χ hχ
      rw [Nat.cast_add t p] at r
      exact r.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply max_le
    · linarith only [Nat.cast_nonneg (α:=ℝ) p]
    · exact sub_le_sub_left (Real.sqrt_le_sqrt (by exact_mod_cast
        (show σ ≤ σ+2*t+p from by omega))) _

end
end EPI.Endpoint
