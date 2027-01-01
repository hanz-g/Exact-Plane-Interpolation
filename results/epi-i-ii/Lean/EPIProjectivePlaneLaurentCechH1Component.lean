import Mathlib.Tactic.Abel

/-! The single-Laurent-monomial summand of the degree-one Čech complex
for the three coordinate opens of the projective plane. On a pair of
charts the omitted variable may not have a negative exponent. -/
namespace EPIProjectivePlaneLaurentCechH1Component
set_option autoImplicit false
universe u

theorem three_coordinate_laurent_cocycle_one_is_coboundary
    {V : Type u} [AddCommGroup V] (e₀ e₁ e₂ : ℤ)
    (a₀₁ a₀₂ a₁₂ : V)
    (h₀₁ : e₂ < 0 → a₀₁ = 0) (h₀₂ : e₁ < 0 → a₀₂ = 0)
    (h₁₂ : e₀ < 0 → a₁₂ = 0)
    (h : a₁₂ - a₀₂ + a₀₁ = 0) :
    ∃ b₀ b₁ b₂ : V,
      (e₁ < 0 ∨ e₂ < 0 → b₀ = 0) ∧
      (e₀ < 0 ∨ e₂ < 0 → b₁ = 0) ∧
      (e₀ < 0 ∨ e₁ < 0 → b₂ = 0) ∧
      b₁ - b₀ = a₀₁ ∧ b₂ - b₀ = a₀₂ ∧ b₂ - b₁ = a₁₂ := by
  have hr : a₁₂ = a₀₂ - a₀₁ := by
    calc
      a₁₂ = (a₁₂ - a₀₂ + a₀₁) + (a₀₂ - a₀₁) := by abel
      _ = _ := by rw [h, zero_add]
  by_cases h₀ : e₀ < 0 <;> by_cases h₁ : e₁ < 0 <;> by_cases h₂ : e₂ < 0
  · exact ⟨0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      (sub_self 0).trans (h₀₁ h₂).symm, (sub_self 0).trans (h₀₂ h₁).symm,
      (sub_self 0).trans (h₁₂ h₀).symm⟩
  · have hz : a₀₁ = 0 := by
      rw [h₁₂ h₀, h₀₂ h₁, zero_sub] at hr
      exact neg_eq_zero.mp hr.symm
    exact ⟨0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      (sub_self 0).trans hz.symm, (sub_self 0).trans (h₀₂ h₁).symm,
      (sub_self 0).trans (h₁₂ h₀).symm⟩
  · have hz : a₀₂ = 0 := by
      rw [h₁₂ h₀, h₀₁ h₂, sub_zero] at hr
      exact hr.symm
    exact ⟨0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      (sub_self 0).trans (h₀₁ h₂).symm, (sub_self 0).trans hz.symm,
      (sub_self 0).trans (h₁₂ h₀).symm⟩
  · have hz : a₀₂ = a₀₁ := by
      rw [h₁₂ h₀] at hr
      exact sub_eq_zero.mp hr.symm
    refine ⟨-a₀₁, 0, 0, fun h' => (h'.elim h₁ h₂).elim, fun _ => rfl, fun _ => rfl,
      ?_, ?_, (sub_self 0).trans (h₁₂ h₀).symm⟩
    · rw [zero_sub, neg_neg]
    · rw [zero_sub, neg_neg, hz]
  · have hz : a₁₂ = 0 := by rw [hr, h₀₂ h₁, h₀₁ h₂, sub_self]
    exact ⟨0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      (sub_self 0).trans (h₀₁ h₂).symm, (sub_self 0).trans (h₀₂ h₁).symm,
      (sub_self 0).trans hz.symm⟩
  · refine ⟨0, a₀₁, 0, fun _ => rfl, fun h' => (h'.elim h₀ h₂).elim, fun _ => rfl,
      sub_zero _, (sub_self 0).trans (h₀₂ h₁).symm, ?_⟩
    rw [hr, h₀₂ h₁]
  · refine ⟨0, 0, a₀₂, fun _ => rfl, fun _ => rfl, fun h' => (h'.elim h₀ h₁).elim,
      (sub_self 0).trans (h₀₁ h₂).symm, sub_zero _, ?_⟩
    rw [hr, h₀₁ h₂]
  · exact ⟨0, a₀₁, a₀₂, fun _ => rfl, fun h' => (h'.elim h₀ h₂).elim,
      fun h' => (h'.elim h₀ h₁).elim, sub_zero _, sub_zero _, hr.symm⟩

end EPIProjectivePlaneLaurentCechH1Component
