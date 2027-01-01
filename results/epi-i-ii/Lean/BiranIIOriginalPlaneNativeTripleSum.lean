import BiranIIOriginalPlaneActualCechPrimitive

/-! The missing top Laurent cochain calculation on the same original
three-coordinate P². If D ≥ -2 then each degree-D Laurent monomial has
at least one nonnegative exponent, hence a literal section on one of
the actual pair opens. This is an exact sum of restrictions, before
the derived Mayer-Vietoris comparison. -/
namespace BiranII.OriginalPlaneNativeTripleSum
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.OriginalPlaneActualCechPrimitive
open BiranII.OriginalPlaneLaurentSectionReadback BiranII.OriginalPlaneLaurentCoefficients
open BiranII.OriginalPlaneLaurentCocycleCore EPIProjectivePlaneLaurentCechH1FiniteSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [CommRing k]

private theorem degree_pair (i j : Fin 3) :
    (originalLaurentPair k i j).exponent.degree = 2 := by
  change Finsupp.degree (Finsupp.single i 1 + Finsupp.single j 1) = 2
  simp only [map_add,Finsupp.degree_single]

private theorem degree_triple :
    (originalLaurentTriple k 0 1 2).exponent.degree = 3 := by
  change Finsupp.degree ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 1 1) +
    Finsupp.single 2 1) = 3
  simp only [map_add,Finsupp.degree_single]

/-- A section on the actual triple chart is the sum of restrictions
from its three actual pair charts for every integer degree at least -2. -/
theorem actual_original_plane_O_triple_sum (D : ℤ) (hD : -2 ≤ D)
    (s : Γ(O k D,T k)) :
    ∃ (s₀₁ : Γ(O k D,P k 0 1)) (s₀₂ : Γ(O k D,P k 0 2)) (s₁₂ : Γ(O k D,P k 1 2)),
      originalPlaneRes k D (actual_triple_open_pair k 0 1) s₀₁ +
        originalPlaneRes k D (actual_triple_open_pair k 0 2) s₀₂ +
        originalPlaneRes k D (actual_triple_open_pair k 1 2) s₁₂ = s := by
  classical
  let C₀₁ := originalLaurentPair k 0 1
  let C₀₂ := originalLaurentPair k 0 2
  let C₁₂ := originalLaurentPair k 1 2
  let C := originalLaurentTriple k 0 1 2
  obtain ⟨F,hF⟩ := actual_laurent_section_code_on_weight k C (degree_triple k) s
  let F₀₁ := Finsupp.filter (fun e : PlaneLaurentDegree D => 0 ≤ e.1 2) F
  let F₀₂ := Finsupp.filter (fun e : PlaneLaurentDegree D => ¬ 0 ≤ e.1 2 ∧ 0 ≤ e.1 1) F
  let F₁₂ := Finsupp.filter (fun e : PlaneLaurentDegree D => ¬ 0 ≤ e.1 2 ∧ ¬ 0 ≤ e.1 1) F
  have hsum : F₀₁ + F₀₂ + F₁₂ = F := by
    ext e
    simp only [F₀₁,F₀₂,F₁₂,Finsupp.add_apply,Finsupp.filter_apply]
    by_cases h₂ : 0 ≤ e.1 2
    · simp [h₂]
    · by_cases h₁ : 0 ≤ e.1 1
      · simp [h₂,h₁]
      · simp [h₂,h₁]
  have h₂ (e : PlaneLaurentDegree D) (he : e ∈ F₀₁.support) : 0 ≤ e.1 2 := by
    change e ∈ F.support.filter (fun z : PlaneLaurentDegree D => 0 ≤ z.1 2) at he
    exact (Finset.mem_filter.mp he).2
  have h₁ (e : PlaneLaurentDegree D) (he : e ∈ F₀₂.support) : 0 ≤ e.1 1 := by
    change e ∈ F.support.filter (fun z : PlaneLaurentDegree D => ¬ 0 ≤ z.1 2 ∧ 0 ≤ z.1 1) at he
    exact (Finset.mem_filter.mp he).2.2
  have h₀ (e : PlaneLaurentDegree D) (he : e ∈ F₁₂.support) : 0 ≤ e.1 0 := by
    change e ∈ F.support.filter (fun z : PlaneLaurentDegree D => ¬ 0 ≤ z.1 2 ∧ ¬ 0 ≤ z.1 1) at he
    obtain ⟨hn₂,hn₁⟩ := (Finset.mem_filter.mp he).2
    have hd := e.property
    omega
  have h01 (e : PlaneLaurentDegree D) (he : e ∈ F₀₁.support) (j : Fin 3)
      (hj : C₀₁.exponent j = 0) : 0 ≤ e.1 j := by
    fin_cases j
    · change ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 1 1 : Fin 3 →₀ ℕ) 0) = 0 at hj
      simp at hj
    · change ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1) = 0 at hj
      simp at hj
    · exact h₂ e he
  have h02 (e : PlaneLaurentDegree D) (he : e ∈ F₀₂.support) (j : Fin 3)
      (hj : C₀₂.exponent j = 0) : 0 ≤ e.1 j := by
    fin_cases j
    · change ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 0) = 0 at hj
      simp at hj
    · exact h₁ e he
    · change ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2) = 0 at hj
      simp at hj
  have h12 (e : PlaneLaurentDegree D) (he : e ∈ F₁₂.support) (j : Fin 3)
      (hj : C₁₂.exponent j = 0) : 0 ≤ e.1 j := by
    fin_cases j
    · exact h₀ e he
    · change ((Finsupp.single (1 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 1) = 0 at hj
      simp at hj
    · change ((Finsupp.single (1 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2) = 0 at hj
      simp at hj
  obtain ⟨s₀₁,hs₀₁⟩ :=
    actual_laurent_code_lifts_to_original_section k C₀₁ (degree_pair k 0 1) (by decide) D F₀₁ h01
  obtain ⟨s₀₂,hs₀₂⟩ :=
    actual_laurent_code_lifts_to_original_section k C₀₂ (degree_pair k 0 2) (by decide) D F₀₂ h02
  obtain ⟨s₁₂,hs₁₂⟩ :=
    actual_laurent_code_lifts_to_original_section k C₁₂ (degree_pair k 1 2) (by decide) D F₁₂ h12
  let em : PlaneLaurentDegree D ↪ (Fin 3 → ℤ) := Function.Embedding.subtype _
  let φ : (PlaneLaurentDegree D →₀ k) →+ (Fin 3 → ℤ) →₀ k := Finsupp.embDomain.addMonoidHom em
  change originalLaurentCodeHom k C₀₁ D s₀₁ = φ F₀₁ at hs₀₁
  change originalLaurentCodeHom k C₀₂ D s₀₂ = φ F₀₂ at hs₀₂
  change originalLaurentCodeHom k C₁₂ D s₁₂ = φ F₁₂ at hs₁₂
  change φ F = originalLaurentCodeHom k C D s at hF
  refine ⟨s₀₁,s₀₂,s₁₂,?_⟩
  apply original_laurent_code_add_hom_injective k C D
  rw [map_add,map_add]
  change originalLaurentCodeHom k C D
      ((O k D).presheaf.map (homOfLE (actual_triple_open_pair k 0 1)).op s₀₁) +
    originalLaurentCodeHom k C D
      ((O k D).presheaf.map (homOfLE (actual_triple_open_pair k 0 2)).op s₀₂) +
    originalLaurentCodeHom k C D
      ((O k D).presheaf.map (homOfLE (actual_triple_open_pair k 1 2)).op s₁₂) = _
  rw [original_laurent_code_hom_restriction,original_laurent_code_hom_restriction,
    original_laurent_code_hom_restriction,hs₀₁,hs₀₂,hs₁₂,← hF]
  simpa only [map_add] using congrArg φ hsum

end
end BiranII.OriginalPlaneNativeTripleSum
