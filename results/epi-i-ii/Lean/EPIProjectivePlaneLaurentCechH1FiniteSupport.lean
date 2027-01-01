import EPIProjectivePlaneLaurentCechH1Component
import Mathlib.Algebra.Group.Finsupp

/-! The Laurent coefficient coboundary keeps the literal total degree, and stays finitely
supported within the union of the three pair supports. This is the whole Laurent polynomial
cochain calculation, not a comparison of those cochains with actual scheme intersections. -/
namespace EPIProjectivePlaneLaurentCechH1FiniteSupport
open EPIProjectivePlaneLaurentCechH1Component
set_option autoImplicit false
universe u

abbrev PlaneLaurentDegree (d : ℤ) := { e : Fin 3 → ℤ // e 0 + e 1 + e 2 = d }

theorem three_coordinate_laurent_cocycle_one_finite_primitive
    {V : Type u} [AddCommGroup V] (d : ℤ)
    (a₀₁ a₀₂ a₁₂ : PlaneLaurentDegree d →₀ V)
    (h₀₁ : ∀ e : PlaneLaurentDegree d, e.1 2 < 0 → a₀₁ e = 0)
    (h₀₂ : ∀ e : PlaneLaurentDegree d, e.1 1 < 0 → a₀₂ e = 0)
    (h₁₂ : ∀ e : PlaneLaurentDegree d, e.1 0 < 0 → a₁₂ e = 0)
    (h : a₁₂ - a₀₂ + a₀₁ = 0) :
    ∃ b₀ b₁ b₂ : PlaneLaurentDegree d →₀ V,
      (∀ e : PlaneLaurentDegree d, e.1 1 < 0 ∨ e.1 2 < 0 → b₀ e = 0) ∧
      (∀ e : PlaneLaurentDegree d, e.1 0 < 0 ∨ e.1 2 < 0 → b₁ e = 0) ∧
      (∀ e : PlaneLaurentDegree d, e.1 0 < 0 ∨ e.1 1 < 0 → b₂ e = 0) ∧
      b₁ - b₀ = a₀₁ ∧ b₂ - b₀ = a₀₂ ∧ b₂ - b₁ = a₁₂ := by
  classical
  have hp (e : PlaneLaurentDegree d) : ∃ b : V × V × V,
      (e.1 1 < 0 ∨ e.1 2 < 0 → b.1 = 0) ∧
      (e.1 0 < 0 ∨ e.1 2 < 0 → b.2.1 = 0) ∧
      (e.1 0 < 0 ∨ e.1 1 < 0 → b.2.2 = 0) ∧
      b.2.1 - b.1 = a₀₁ e ∧ b.2.2 - b.1 = a₀₂ e ∧ b.2.2 - b.2.1 = a₁₂ e := by
    have he : a₁₂ e - a₀₂ e + a₀₁ e = 0 := by
      simpa only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply] using
        congrArg (fun A : PlaneLaurentDegree d →₀ V => A e) h
    obtain ⟨u₀, u₁, u₂, hu⟩ := three_coordinate_laurent_cocycle_one_is_coboundary
      (e.1 0) (e.1 1) (e.1 2) (a₀₁ e) (a₀₂ e) (a₁₂ e) (h₀₁ e) (h₀₂ e) (h₁₂ e) he
    exact ⟨(u₀, u₁, u₂), hu⟩
  let b (e : PlaneLaurentDegree d) := Classical.choose (hp e)
  have hb (e : PlaneLaurentDegree d) := Classical.choose_spec (hp e)
  let S := a₀₁.support ∪ (a₀₂.support ∪ a₁₂.support)
  have hoff (e : PlaneLaurentDegree d) (he : e ∉ S) :
      a₀₁ e = 0 ∧ a₀₂ e = 0 ∧ a₁₂ e = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hz
      exact he (Finset.mem_union.mpr (Or.inl (Finsupp.mem_support_iff.mpr hz)))
    · by_contra hz
      exact he (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finsupp.mem_support_iff.mpr hz)))))
    · by_contra hz
      exact he (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finsupp.mem_support_iff.mpr hz)))))
  let B (f : PlaneLaurentDegree d → V) : PlaneLaurentDegree d →₀ V :=
    Finsupp.onFinset S (fun e => if e ∈ S then f e else 0) (fun e hz => by
      by_contra he
      apply hz
      simp [he])
  have hB (f : PlaneLaurentDegree d → V) (e : PlaneLaurentDegree d) :
      B f e = if e ∈ S then f e else 0 := Finsupp.onFinset_apply
  refine ⟨B (fun e => (b e).1), B (fun e => (b e).2.1), B (fun e => (b e).2.2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hB]
    by_cases hS : e ∈ S
    · simpa [hS] using (hb e).1 he
    · simp [hS]
  · intro e he
    rw [hB]
    by_cases hS : e ∈ S
    · simpa [hS] using (hb e).2.1 he
    · simp [hS]
  · intro e he
    rw [hB]
    by_cases hS : e ∈ S
    · simpa [hS] using (hb e).2.2.1 he
    · simp [hS]
  · apply Finsupp.ext
    intro e
    by_cases hS : e ∈ S
    · simpa [Finsupp.sub_apply, hB, hS] using (hb e).2.2.2.1
    · simp [Finsupp.sub_apply, hB, hS, (hoff e hS).1]
  · apply Finsupp.ext
    intro e
    by_cases hS : e ∈ S
    · simpa [Finsupp.sub_apply, hB, hS] using (hb e).2.2.2.2.1
    · simp [Finsupp.sub_apply, hB, hS, (hoff e hS).2.1]
  · apply Finsupp.ext
    intro e
    by_cases hS : e ∈ S
    · simpa [Finsupp.sub_apply, hB, hS] using (hb e).2.2.2.2.2
    · simp [Finsupp.sub_apply, hB, hS, (hoff e hS).2.2]

end EPIProjectivePlaneLaurentCechH1FiniteSupport
