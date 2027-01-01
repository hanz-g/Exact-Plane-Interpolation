import EPIProjectivePlaneLaurentCechH1Component
import BiranIIPlaneLaurentHomogeneousFraction
import Mathlib.Tactic.FinCases

/-! Laurent cochains on the coordinate-origin Rees charts have variable
total degree constrained to the nonnegative half-space. The existing
single coefficient primitive applies without a new numerical proof;
the output support stays in the union of the actual input supports. -/
namespace BiranII.NativeThreeReesLaurentCone
open EPIProjectivePlaneLaurentCechH1Component
open BiranII.PlaneLaurentHomogeneousFraction
set_option autoImplicit false
noncomputable section
universe u
abbrev Exponent := Fin 3 → ℤ
variable {V : Type u} [AddCommGroup V]

def InCone (a : Exponent →₀ V) : Prop :=
  ∀ e ∈ a.support, 0 ≤ planeSignedDegree e

theorem native_three_Rees_cone_cocycle_finite_primitive
    (a₀₁ a₀₂ a₁₂ : Exponent →₀ V)
    (hD₀₁ : InCone a₀₁) (hD₀₂ : InCone a₀₂) (hD₁₂ : InCone a₁₂)
    (h₀₁ : ∀ e : Exponent, e 2 < 0 → a₀₁ e = 0)
    (h₀₂ : ∀ e : Exponent, e 1 < 0 → a₀₂ e = 0)
    (h₁₂ : ∀ e : Exponent, e 0 < 0 → a₁₂ e = 0)
    (h : a₁₂ - a₀₂ + a₀₁ = 0) :
    ∃ b₀ b₁ b₂ : Exponent →₀ V,
      InCone b₀ ∧ InCone b₁ ∧ InCone b₂ ∧
      (∀ e : Exponent, e 1 < 0 ∨ e 2 < 0 → b₀ e = 0) ∧
      (∀ e : Exponent, e 0 < 0 ∨ e 2 < 0 → b₁ e = 0) ∧
      (∀ e : Exponent, e 0 < 0 ∨ e 1 < 0 → b₂ e = 0) ∧
      b₁ - b₀ = a₀₁ ∧ b₂ - b₀ = a₀₂ ∧ b₂ - b₁ = a₁₂ := by
  classical
  have hp (e : Exponent) : ∃ b : V × V × V,
      (e 1 < 0 ∨ e 2 < 0 → b.1 = 0) ∧
      (e 0 < 0 ∨ e 2 < 0 → b.2.1 = 0) ∧
      (e 0 < 0 ∨ e 1 < 0 → b.2.2 = 0) ∧
      b.2.1 - b.1 = a₀₁ e ∧ b.2.2 - b.1 = a₀₂ e ∧ b.2.2 - b.2.1 = a₁₂ e := by
    have he : a₁₂ e - a₀₂ e + a₀₁ e = 0 := by
      simpa only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply] using
        congrArg (fun f : Exponent →₀ V => f e) h
    obtain ⟨u₀,u₁,u₂,hu⟩ := three_coordinate_laurent_cocycle_one_is_coboundary
      (e 0) (e 1) (e 2) (a₀₁ e) (a₀₂ e) (a₁₂ e) (h₀₁ e) (h₀₂ e) (h₁₂ e) he
    exact ⟨(u₀,u₁,u₂),hu⟩
  let b (e : Exponent) := Classical.choose (hp e)
  have hb (e : Exponent) := Classical.choose_spec (hp e)
  let S := a₀₁.support ∪ (a₀₂.support ∪ a₁₂.support)
  have hCone (e : Exponent) (he : e ∈ S) : 0 ≤ planeSignedDegree e := by
    rcases Finset.mem_union.mp he with h₀ | h₁
    · exact hD₀₁ e h₀
    · rcases Finset.mem_union.mp h₁ with h₀ | h₁
      · exact hD₀₂ e h₀
      · exact hD₁₂ e h₁
  have hoff (e : Exponent) (he : e ∉ S) :
      a₀₁ e = 0 ∧ a₀₂ e = 0 ∧ a₁₂ e = 0 := by
    refine ⟨?_,?_,?_⟩
    · by_contra hz
      exact he (Finset.mem_union.mpr (Or.inl (Finsupp.mem_support_iff.mpr hz)))
    · by_contra hz
      exact he (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finsupp.mem_support_iff.mpr hz)))))
    · by_contra hz
      exact he (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finsupp.mem_support_iff.mpr hz)))))
  let B (f : Exponent → V) : Exponent →₀ V :=
    Finsupp.onFinset S (fun e => if e ∈ S then f e else 0) (fun e hz => by
      by_contra he
      apply hz
      simp [he])
  have hB (f : Exponent → V) (e : Exponent) :
      B f e = if e ∈ S then f e else 0 := Finsupp.onFinset_apply
  have hBC (f : Exponent → V) : InCone (B f) := by
    intro e he
    apply hCone e
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) ((hB f e).trans (ite_eq_right hn))
  refine ⟨B (fun e => (b e).1),B (fun e => (b e).2.1),B (fun e => (b e).2.2),
    hBC _,hBC _,hBC _,?_,?_,?_,?_,?_,?_⟩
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
  · ext e
    by_cases hS : e ∈ S
    · simpa [Finsupp.sub_apply,hB,hS] using (hb e).2.2.2.1
    · simp [Finsupp.sub_apply,hB,hS,(hoff e hS).1]
  · ext e
    by_cases hS : e ∈ S
    · simpa [Finsupp.sub_apply,hB,hS] using (hb e).2.2.2.2.1
    · simp [Finsupp.sub_apply,hB,hS,(hoff e hS).2.1]
  · ext e
    by_cases hS : e ∈ S
    · simpa [Finsupp.sub_apply,hB,hS] using (hb e).2.2.2.2.2
    · simp [Finsupp.sub_apply,hB,hS,(hoff e hS).2.2]

theorem native_three_Rees_cone_triple_sum (a : Exponent →₀ V) (hD : InCone a) :
    ∃ a₀₁ a₀₂ a₁₂ : Exponent →₀ V,
      InCone a₀₁ ∧ InCone a₀₂ ∧ InCone a₁₂ ∧
      (∀ e ∈ a₀₁.support, 0 ≤ e 2) ∧
      (∀ e ∈ a₀₂.support, 0 ≤ e 1) ∧
      (∀ e ∈ a₁₂.support, 0 ≤ e 0) ∧ a₀₁+a₀₂+a₁₂=a := by
  classical
  let a₀₁ := Finsupp.filter (fun e : Exponent => 0 ≤ e 2) a
  let a₀₂ := Finsupp.filter (fun e : Exponent => ¬ 0 ≤ e 2 ∧ 0 ≤ e 1) a
  let a₁₂ := Finsupp.filter (fun e : Exponent => ¬ 0 ≤ e 2 ∧ ¬ 0 ≤ e 1) a
  have hF (p : Exponent → Prop) [DecidablePred p] : InCone (Finsupp.filter p a) := by
    intro e he
    change e ∈ a.support.filter p at he
    exact hD e (Finset.mem_filter.mp he).1
  refine ⟨a₀₁,a₀₂,a₁₂,hF _,hF _,hF _,?_,?_,?_,?_⟩
  · intro e he
    change e ∈ a.support.filter (fun z : Exponent => 0 ≤ z 2) at he
    exact (Finset.mem_filter.mp he).2
  · intro e he
    change e ∈ a.support.filter (fun z : Exponent => ¬ 0 ≤ z 2 ∧ 0 ≤ z 1) at he
    exact (Finset.mem_filter.mp he).2.2
  · intro e he
    change e ∈ a.support.filter (fun z : Exponent => ¬ 0 ≤ z 2 ∧ ¬ 0 ≤ z 1) at he
    obtain ⟨ha,hn₂,hn₁⟩ := Finset.mem_filter.mp he
    have hd := hD e ha
    change 0 ≤ e 0 + e 1 + e 2 at hd
    omega
  · ext e
    simp only [a₀₁,a₀₂,a₁₂,Finsupp.add_apply,Finsupp.filter_apply]
    by_cases h₂ : 0 ≤ e 2
    · simp [h₂]
    · by_cases h₁ : 0 ≤ e 1
      · simp [h₂,h₁]
      · simp [h₂,h₁]

end
end BiranII.NativeThreeReesLaurentCone
