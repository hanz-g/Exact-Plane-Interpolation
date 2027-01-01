import BiranIIOriginalPlaneLaurentCocycleCore
import Mathlib.Tactic.FinCases

/-! Every literal degree-D cocycle on the genuine three standard opens of
the original P² twisting sheaf has actual native section primitives.
No derived cohomology is identified before the separate flasque argument. -/
namespace BiranII.OriginalPlaneActualCechPrimitive
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.OriginalPlaneLaurentFractionRestrictions
open BiranII.OriginalPlaneLaurentSectionReadback BiranII.OriginalPlaneLaurentCoefficients
open BiranII.OriginalPlaneLaurentCocycleCore EPIProjectivePlaneLaurentCechH1FiniteSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [CommRing k]

abbrev S (i : Fin 3) := productOpen k (originalLaurentSingle k i).v
abbrev P (i j : Fin 3) := productOpen k (originalLaurentPair k i j).v
abbrev T := productOpen k (originalLaurentTriple k 0 1 2).v
abbrev O (D : ℤ) := Proj.twistingSheaf (planeGrading k) D

theorem actual_single_open_eq_baseOpen (i : Fin 3) : S k i = baseOpen k i := rfl

theorem actual_pair_open_left (i j : Fin 3) : P k i j ≤ S k i := by
  rw [actual_single_open_eq_baseOpen, show P k i j = baseOpen k i ⊓ baseOpen k j
    from original_pair_open k i j]
  exact inf_le_left

theorem actual_pair_open_right (i j : Fin 3) : P k i j ≤ S k j := by
  rw [actual_single_open_eq_baseOpen, show P k i j = baseOpen k i ⊓ baseOpen k j
    from original_pair_open k i j]
  exact inf_le_right

theorem actual_triple_open_single (i : Fin 3) : T k ≤ S k i := by
  rw [actual_single_open_eq_baseOpen, show T k = (baseOpen k 0 ⊓ baseOpen k 1) ⊓ baseOpen k 2
    from original_triple_open k 0 1 2]
  fin_cases i
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right

theorem actual_triple_open_pair (i j : Fin 3) : T k ≤ P k i j := by
  rw [show P k i j = baseOpen k i ⊓ baseOpen k j from original_pair_open k i j]
  exact le_inf (actual_triple_open_single k i) (actual_triple_open_single k j)

def originalPlaneRes (D : ℤ) {U V : (Proj (planeGrading k)).Opens} (h : U ≤ V)
    (s : Γ(O k D,V)) : Γ(O k D,U) :=
  (O k D).presheaf.map (homOfLE h).op s

private theorem degree_single (i : Fin 3) : (originalLaurentSingle k i).exponent.degree = 1 := by
  exact Finsupp.degree_single i 1

private theorem degree_pair (i j : Fin 3) : (originalLaurentPair k i j).exponent.degree = 2 := by
  change Finsupp.degree (Finsupp.single i 1 + Finsupp.single j 1) = 2
  simp only [map_add,Finsupp.degree_single]

private theorem lift_single_coefficients (i : Fin 3) (D : ℤ) (f : PlaneLaurentDegree D →₀ k)
    (hf : ∀ (u : PlaneLaurentDegree D) (j : Fin 3), j ≠ i → u.1 j < 0 → f u = 0) :
    ∃ s : Γ(O k D,S k i), originalLaurentCodeHom k (originalLaurentSingle k i) D s =
      Finsupp.embDomain (Function.Embedding.subtype _) f := by
  apply actual_laurent_code_lifts_to_original_section k _ (degree_single k i) Nat.one_pos D f
  intro e he j hj
  have hn : j ≠ i := by
    intro hji
    subst j
    change Finsupp.single i 1 i = 0 at hj
    simp at hj
  exact le_of_not_gt (fun h => (Finsupp.mem_support_iff.mp he) (hf e j hn h))

private theorem code_outside_zero
    (D : ℤ) {d : ℕ} (C : OriginalMonomialChart k d) (hDeg : C.exponent.degree = d)
    (s : Γ(O k D,productOpen k C.v)) (f : PlaneLaurentDegree D →₀ k)
    (hCode : Finsupp.embDomain (Function.Embedding.subtype _) f = originalLaurentCodeHom k C D s)
    (e : PlaneLaurentDegree D) (i : Fin 3) (hi : C.exponent i = 0) (he : e.1 i < 0) :
    f e = 0 := by
  have hz := (actual_laurent_finite_code_degree_and_sign k C hDeg s).2 e.1 i hi he
  change originalLaurentCodeHom k C D s e.1 = 0 at hz
  let em : PlaneLaurentDegree D ↪ (Fin 3 → ℤ) := Function.Embedding.subtype _
  change Finsupp.embDomain em f = originalLaurentCodeHom k C D s at hCode
  rw [← hCode] at hz
  change Finsupp.embDomain em f (em e) = 0 at hz
  exact (Finsupp.embDomain_apply_self em f e).symm.trans hz

theorem actual_original_plane_O_cocycle_is_native_coboundary (D : ℤ)
    (s₀₁ : Γ(O k D,P k 0 1)) (s₀₂ : Γ(O k D,P k 0 2)) (s₁₂ : Γ(O k D,P k 1 2))
    (h : originalPlaneRes k D (actual_triple_open_pair k 1 2) s₁₂ -
      originalPlaneRes k D (actual_triple_open_pair k 0 2) s₀₂ +
      originalPlaneRes k D (actual_triple_open_pair k 0 1) s₀₁ = 0) :
    ∃ (s₀ : Γ(O k D,S k 0)) (s₁ : Γ(O k D,S k 1)) (s₂ : Γ(O k D,S k 2)),
      originalPlaneRes k D (actual_pair_open_right k 0 1) s₁ -
        originalPlaneRes k D (actual_pair_open_left k 0 1) s₀ = s₀₁ ∧
      originalPlaneRes k D (actual_pair_open_right k 0 2) s₂ -
        originalPlaneRes k D (actual_pair_open_left k 0 2) s₀ = s₀₂ ∧
      originalPlaneRes k D (actual_pair_open_right k 1 2) s₂ -
        originalPlaneRes k D (actual_pair_open_left k 1 2) s₁ = s₁₂ := by
  let C₀₁ := originalLaurentPair k 0 1
  let C₀₂ := originalLaurentPair k 0 2
  let C₁₂ := originalLaurentPair k 1 2
  let C := originalLaurentTriple k 0 1 2
  obtain ⟨F₀₁,hF₀₁⟩ := actual_laurent_section_code_on_weight k C₀₁ (degree_pair k 0 1) s₀₁
  obtain ⟨F₀₂,hF₀₂⟩ := actual_laurent_section_code_on_weight k C₀₂ (degree_pair k 0 2) s₀₂
  obtain ⟨F₁₂,hF₁₂⟩ := actual_laurent_section_code_on_weight k C₁₂ (degree_pair k 1 2) s₁₂
  have hSigned : F₁₂ - F₀₂ + F₀₁ = 0 := original_laurent_signed_cocycle_from_actual_native_restrictions
    k C C₀₁ C₀₂ C₁₂ (actual_triple_open_pair k 0 1) (actual_triple_open_pair k 0 2)
    (actual_triple_open_pair k 1 2) D s₀₁ s₀₂ s₁₂ F₀₁ F₀₂ F₁₂ hF₀₁ hF₀₂ hF₁₂ h
  have h₀₁ (e : PlaneLaurentDegree D) (he : e.1 2 < 0) : F₀₁ e = 0 :=
    code_outside_zero k D C₀₁ (degree_pair k 0 1) s₀₁ F₀₁ hF₀₁ e 2 (by
      change ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 1 1 : Fin 3 →₀ ℕ) 2) = 0
      simp) he
  have h₀₂ (e : PlaneLaurentDegree D) (he : e.1 1 < 0) : F₀₂ e = 0 :=
    code_outside_zero k D C₀₂ (degree_pair k 0 2) s₀₂ F₀₂ hF₀₂ e 1 (by
      change ((Finsupp.single (0 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 1) = 0
      simp) he
  have h₁₂ (e : PlaneLaurentDegree D) (he : e.1 0 < 0) : F₁₂ e = 0 :=
    code_outside_zero k D C₁₂ (degree_pair k 1 2) s₁₂ F₁₂ hF₁₂ e 0 (by
      change ((Finsupp.single (1 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 0) = 0
      simp) he
  obtain ⟨F₀,F₁,F₂,z₀,z₁,z₂,h₁₀,h₂₀,h₂₁⟩ :=
    three_coordinate_laurent_cocycle_one_finite_primitive D F₀₁ F₀₂ F₁₂ h₀₁ h₀₂ h₁₂ hSigned
  obtain ⟨s₀,hs₀⟩ := lift_single_coefficients k 0 D F₀ (by
    intro e j hj he
    fin_cases j
    · exact False.elim (hj rfl)
    · exact z₀ e (Or.inl he)
    · exact z₀ e (Or.inr he))
  obtain ⟨s₁,hs₁⟩ := lift_single_coefficients k 1 D F₁ (by
    intro e j hj he
    fin_cases j
    · exact z₁ e (Or.inl he)
    · exact False.elim (hj rfl)
    · exact z₁ e (Or.inr he))
  obtain ⟨s₂,hs₂⟩ := lift_single_coefficients k 2 D F₂ (by
    intro e j hj he
    fin_cases j
    · exact z₂ e (Or.inl he)
    · exact z₂ e (Or.inr he)
    · exact False.elim (hj rfl))
  let em : PlaneLaurentDegree D ↪ (Fin 3 → ℤ) := Function.Embedding.subtype _
  let φ : (PlaneLaurentDegree D →₀ k) →+ (Fin 3 → ℤ) →₀ k := Finsupp.embDomain.addMonoidHom em
  change φ F₀₁ = originalLaurentCodeHom k C₀₁ D s₀₁ at hF₀₁
  change φ F₀₂ = originalLaurentCodeHom k C₀₂ D s₀₂ at hF₀₂
  change φ F₁₂ = originalLaurentCodeHom k C₁₂ D s₁₂ at hF₁₂
  change originalLaurentCodeHom k (originalLaurentSingle k 0) D s₀ = φ F₀ at hs₀
  change originalLaurentCodeHom k (originalLaurentSingle k 1) D s₁ = φ F₁ at hs₁
  change originalLaurentCodeHom k (originalLaurentSingle k 2) D s₂ = φ F₂ at hs₂
  refine ⟨s₀,s₁,s₂,?_,?_,?_⟩
  · apply original_laurent_code_add_hom_injective k C₀₁ D
    rw [map_sub]
    change originalLaurentCodeHom k C₀₁ D
      ((O k D).presheaf.map (homOfLE (actual_pair_open_right k 0 1)).op s₁) -
      originalLaurentCodeHom k C₀₁ D
      ((O k D).presheaf.map (homOfLE (actual_pair_open_left k 0 1)).op s₀) = _
    rw [original_laurent_code_hom_restriction,original_laurent_code_hom_restriction,hs₀,hs₁,← hF₀₁]
    exact (map_sub φ F₁ F₀).symm.trans (congrArg φ h₁₀)
  · apply original_laurent_code_add_hom_injective k C₀₂ D
    rw [map_sub]
    change originalLaurentCodeHom k C₀₂ D
      ((O k D).presheaf.map (homOfLE (actual_pair_open_right k 0 2)).op s₂) -
      originalLaurentCodeHom k C₀₂ D
      ((O k D).presheaf.map (homOfLE (actual_pair_open_left k 0 2)).op s₀) = _
    rw [original_laurent_code_hom_restriction,original_laurent_code_hom_restriction,hs₀,hs₂,← hF₀₂]
    exact (map_sub φ F₂ F₀).symm.trans (congrArg φ h₂₀)
  · apply original_laurent_code_add_hom_injective k C₁₂ D
    rw [map_sub]
    change originalLaurentCodeHom k C₁₂ D
      ((O k D).presheaf.map (homOfLE (actual_pair_open_right k 1 2)).op s₂) -
      originalLaurentCodeHom k C₁₂ D
      ((O k D).presheaf.map (homOfLE (actual_pair_open_left k 1 2)).op s₁) = _
    rw [original_laurent_code_hom_restriction,original_laurent_code_hom_restriction,hs₁,hs₂,← hF₁₂]
    exact (map_sub φ F₂ F₁).symm.trans (congrArg φ h₂₁)

end
end BiranII.OriginalPlaneActualCechPrimitive
