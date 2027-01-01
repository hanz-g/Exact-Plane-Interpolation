import BiranIIOriginalPlaneLaurentSectionDifference
import BiranIIPlaneLaurentHomogeneousFraction
import EPIProjectivePlaneLaurentCechH1FiniteSupport

/-! The exact original O(D) on any monomial basic open has the homogeneous
finite Laurent code, and every allowed Laurent cochain lifts to a literal
section of the same original sheaf. This supplies the real chart comparison
for the existing Fin3 signed primitive. -/
namespace BiranII.OriginalPlaneLaurentCoefficients
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.PlaneLaurentFractionCode BiranII.OriginalPlaneLaurentSectionReadback
open BiranII.OriginalPlaneLaurentSectionDifference BiranII.PlaneLaurentHomogeneousFraction
open EPIProjectivePlaneLaurentCechH1FiniteSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [CommRing k]

theorem actual_laurent_finite_code_degree_and_sign
    {d : ℕ} (C : OriginalMonomialChart k d) (hDeg : C.exponent.degree = d) {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) :
    (∀ u ∈ (actualOriginalLaurentSection k C s).support, planeSignedDegree u = D) ∧
    (∀ (u : Fin 3 → ℤ) (i : Fin 3), C.exponent i = 0 → u i < 0 →
      actualOriginalLaurentSection k C s u = 0) := by
  let p := chosenOriginalFraction k C D s
  constructor
  · intro u hu
    have hCode : planeFractionLaurent (p.N • C.exponent) p.numerator.val u ≠ 0 :=
      Finsupp.mem_support_iff.mp hu
    have h := homogeneous_fraction_code_has_signed_degree (p.N • C.exponent) p.numerator.val
      p.numerator.property u hCode
    rw [plane_denominator_nsmul_degree, hDeg, p.degree_eq, add_sub_cancel_left] at h
    exact h
  · intro u i hi hu
    have hpi : (p.N • C.exponent) i = 0 := by
      simp only [Finsupp.nsmul_apply, nsmul_eq_mul, hi, mul_zero]
    exact plane_fraction_laurent_neg_outside_denominator (p.N • C.exponent)
      p.numerator.val i hpi u hu

theorem actual_laurent_code_lifts_to_original_section
    {d : ℕ} (C : OriginalMonomialChart k d) (hDeg : C.exponent.degree = d)
    (hd : 0 < d) (D : ℤ) (F : PlaneLaurentDegree D →₀ k)
    (hF : ∀ e ∈ F.support, ∀ i : Fin 3, C.exponent i = 0 → 0 ≤ e.1 i) :
    ∃ s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v),
      actualOriginalLaurentSection k C s = Finsupp.embDomain (Function.Embedding.subtype _) F := by
  classical
  let em : PlaneLaurentDegree D ↪ (Fin 3 → ℤ) := Function.Embedding.subtype _
  let G := Finsupp.embDomain em F
  have hG (e : Fin 3 → ℤ) (he : e ∈ G.support) :
      ∀ i : Fin 3, C.exponent i = 0 → 0 ≤ e i := by
    change e ∈ (Finsupp.embDomain em F).support at he
    rw [Finsupp.support_embDomain] at he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    exact hF z hz
  have hDG (e : Fin 3 → ℤ) (he : e ∈ G.support) : planeSignedDegree e = D := by
    change e ∈ (Finsupp.embDomain em F).support at he
    rw [Finsupp.support_embDomain] at he
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp he
    exact z.property
  have hp : 0 < C.exponent.degree := hDeg.symm ▸ hd
  obtain ⟨N,n,P,hn,hP,hEq⟩ := homogeneous_laurent_is_literal_homogeneous_fraction C.exponent D hp G hG hDG
  have hn' : (n : ℤ) = (N*d : ℕ) + D := by simpa only [hDeg] using hn
  let f : planeGrading k n := ⟨P,hP⟩
  let s := productFraction k C.v hn' f
  exact ⟨s,(actual_original_laurent_section_is_any_fraction_code k C s hn' f rfl).trans hEq⟩

theorem actual_laurent_section_code_on_weight
    {d : ℕ} (C : OriginalMonomialChart k d) (hDeg : C.exponent.degree = d) {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) :
    ∃ F : PlaneLaurentDegree D →₀ k,
      Finsupp.embDomain (Function.Embedding.subtype _) F = actualOriginalLaurentSection k C s := by
  apply (Finsupp.mem_range_embDomain_iff
    (Function.Embedding.subtype (fun e : Fin 3 → ℤ => e 0 + e 1 + e 2 = D))
    (actualOriginalLaurentSection k C s)).mpr
  intro e he
  exact ⟨⟨e,(actual_laurent_finite_code_degree_and_sign k C hDeg s).1 e he⟩,rfl⟩

end
end BiranII.OriginalPlaneLaurentCoefficients
