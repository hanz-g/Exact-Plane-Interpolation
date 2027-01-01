import BiranIIOriginalPlaneLaurentCoefficients

/-! Rigid signed comparison on the original O(d) chart readback. The input
is the actual original native overlap condition; no derived cohomology is
identified at this layer. -/
namespace BiranII.OriginalPlaneLaurentCocycleCore
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.OriginalPlaneLaurentSectionReadback BiranII.OriginalPlaneLaurentSectionDifference
open BiranII.OriginalPlaneLaurentCoefficients BiranII.PlaneLaurentHomogeneousFraction
open EPIProjectivePlaneLaurentCechH1FiniteSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [CommRing k]

def originalLaurentCodeHom {d : ℕ} (C : OriginalMonomialChart k d) (D : ℤ) :
    Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v) →+ (Fin 3 → ℤ) →₀ k where
  toFun := actualOriginalLaurentSection k C
  map_zero' := by
    let M := Proj.twistingSheaf (planeGrading k) D
    let z : Γ(M,productOpen k C.v) := 0
    calc
      actualOriginalLaurentSection k C z = actualOriginalLaurentSection k C (z-z) :=
        congrArg (actualOriginalLaurentSection k C) (sub_self z).symm
      _ = _ := (actual_original_laurent_readback_preserves_difference k C z z).trans (sub_self _)
  map_add' s t := by
    have hz : actualOriginalLaurentSection k C (0 : Γ(Proj.twistingSheaf
        (planeGrading k) D,productOpen k C.v)) = 0 := by
      have h := actual_original_laurent_readback_preserves_difference k C (0 : Γ(Proj.twistingSheaf
        (planeGrading k) D,productOpen k C.v)) 0
      simpa only [sub_zero, sub_self] using h
    calc
      actualOriginalLaurentSection k C (s+t) =
          actualOriginalLaurentSection k C (s-(0-t)) := by
        rw [zero_sub,sub_neg_eq_add]
      _ = _ := by
        rw [actual_original_laurent_readback_preserves_difference,
          actual_original_laurent_readback_preserves_difference, hz, zero_sub, sub_neg_eq_add]

theorem original_laurent_code_add_hom_injective {d : ℕ} (C : OriginalMonomialChart k d) (D : ℤ) :
    Function.Injective (originalLaurentCodeHom k C D) :=
  actual_original_laurent_section_injective k C D

theorem original_laurent_code_hom_restriction
    {d d' : ℕ} (C : OriginalMonomialChart k d) (C' : OriginalMonomialChart k d')
    (hC : productOpen k C'.v ≤ productOpen k C.v) (D : ℤ)
    (s : Γ(Proj.twistingSheaf (planeGrading k) D,productOpen k C.v)) :
    originalLaurentCodeHom k C' D
      ((Proj.twistingSheaf (planeGrading k) D).presheaf.map (homOfLE hC).op s) =
    originalLaurentCodeHom k C D s :=
  actual_original_laurent_section_restriction k C C' hC s

theorem original_laurent_signed_cocycle_from_actual_native_restrictions
    {d d₀₁ d₀₂ d₁₂ : ℕ} (C : OriginalMonomialChart k d)
    (C₀₁ : OriginalMonomialChart k d₀₁) (C₀₂ : OriginalMonomialChart k d₀₂)
    (C₁₂ : OriginalMonomialChart k d₁₂)
    (h₀₁ : productOpen k C.v ≤ productOpen k C₀₁.v)
    (h₀₂ : productOpen k C.v ≤ productOpen k C₀₂.v)
    (h₁₂ : productOpen k C.v ≤ productOpen k C₁₂.v) (D : ℤ)
    (s₀₁ : Γ(Proj.twistingSheaf (planeGrading k) D,productOpen k C₀₁.v))
    (s₀₂ : Γ(Proj.twistingSheaf (planeGrading k) D,productOpen k C₀₂.v))
    (s₁₂ : Γ(Proj.twistingSheaf (planeGrading k) D,productOpen k C₁₂.v))
    (F₀₁ F₀₂ F₁₂ : PlaneLaurentDegree D →₀ k) :
    let M := Proj.twistingSheaf (planeGrading k) D
    let e : PlaneLaurentDegree D ↪ (Fin 3 → ℤ) := Function.Embedding.subtype _
    let f : (PlaneLaurentDegree D →₀ k) →+ (Fin 3 → ℤ) →₀ k := Finsupp.embDomain.addMonoidHom e
    ∀ (_hF₀₁ : f F₀₁ = originalLaurentCodeHom k C₀₁ D s₀₁)
      (_hF₀₂ : f F₀₂ = originalLaurentCodeHom k C₀₂ D s₀₂)
      (_hF₁₂ : f F₁₂ = originalLaurentCodeHom k C₁₂ D s₁₂)
      (_hCocycle : M.presheaf.map (homOfLE h₁₂).op s₁₂ -
        M.presheaf.map (homOfLE h₀₂).op s₀₂ +
        M.presheaf.map (homOfLE h₀₁).op s₀₁ = 0),
      F₁₂ - F₀₂ + F₀₁ = 0 := by
  intro M e f hF₀₁ hF₀₂ hF₁₂ hCocycle
  have hInj : Function.Injective f := Finsupp.embDomain_injective e
  apply hInj
  rw [map_add,map_sub,map_zero,hF₀₁,hF₀₂,hF₁₂]
  have h := congrArg (originalLaurentCodeHom k C D) hCocycle
  rw [map_add,map_sub,map_zero,
    original_laurent_code_hom_restriction k C₁₂ C h₁₂ D s₁₂,
    original_laurent_code_hom_restriction k C₀₂ C h₀₂ D s₀₂,
    original_laurent_code_hom_restriction k C₀₁ C h₀₁ D s₀₁] at h
  exact h

end
end BiranII.OriginalPlaneLaurentCocycleCore
