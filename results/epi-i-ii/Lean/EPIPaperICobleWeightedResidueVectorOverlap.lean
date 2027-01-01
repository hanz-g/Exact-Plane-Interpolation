import EPIPaperICobleWeightedActualCoefficientClasses
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-! Pass the diagonal transition on each (1,2)-weighted monomial to
the literal leading residue vector. Compare representatives modulo
the same next actual weight ideal and the same actual pair ideal. -/
noncomputable section
namespace EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

theorem homogeneousWeightLift_as_graph_sum (U V : R) (l : ℕ) (c : ℕ → R) :
    homogeneousWeightLift U V l c =
      ∑ j ∈ Finset.range (l/2+1), c j * (U^(l-2*j)*V^j) := by
  induction l using Nat.twoStepInduction generalizing c with
  | zero => simp [homogeneousWeightLift]
  | one => simp [homogeneousWeightLift]
  | more l ih _ =>
    rw [homogeneousWeightLift,ih,show (l+2)/2+1 = (l/2+1)+1 by omega]
    have hsum : V * (∑ j ∈ Finset.range (l/2+1), c (j+1) * (U^(l-2*j)*V^j)) =
        ∑ j ∈ Finset.range (l/2+1), c (j+1) * (U^((l+2)-2*(j+1))*V^(j+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show (l+2)-2*(j+1) = l-2*j by omega,pow_succ]
      ac_rfl
    rw [hsum,Finset.sum_range_succ' (fun j : ℕ => c j * (U^((l+2)-2*j)*V^j)) (l/2+1)]
    simp only [Nat.mul_zero,Nat.sub_zero,pow_zero,mul_one]
    exact add_comm _ _

theorem homogeneousWeightLift_mul_coeff (U V k : R) (l : ℕ) (c : ℕ → R) :
    homogeneousWeightLift U V l (fun j => k * c j) = k * homogeneousWeightLift U V l c := by
  simp only [homogeneousWeightLift_as_graph_sum, Finset.mul_sum, mul_assoc]

theorem whole_weighted_lift_overlap_scale (U₀ V₀ U₁ V₁ z : R)
    (hm : ∀ i j : ℕ, U₁^i*V₁^j - z^(i+2*j)*(U₀^i*V₀^j) ∈ weightIdeal U₀ V₀ (i+2*j+1))
    (l : ℕ) (c : ℕ → R) :
    homogeneousWeightLift U₁ V₁ l c - z^l * homogeneousWeightLift U₀ V₀ l c ∈ weightIdeal U₀ V₀ (l+1) := by
  rw [homogeneousWeightLift_as_graph_sum,homogeneousWeightLift_as_graph_sum,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (weightIdeal U₀ V₀ (l+1)).sum_mem
  intro j hj
  have hj' : j < l/2+1 := Finset.mem_range.mp hj
  have hIdx : l-2*j+2*j = l := by omega
  have h := hm (l-2*j) j
  rw [hIdx] at h
  have h' := (weightIdeal U₀ V₀ (l+1)).mul_mem_left (c j) h
  convert h' using 1
  ring

theorem weighted_residue_vector_overlap_scale
    (U₀ V₀ U₁ V₁ z k : R)
    (hV : IsLeftRegular V₀)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V₀} : Set R)) U₀))
    (hI : ∀ l, weightIdeal U₁ V₁ l = weightIdeal U₀ V₀ l)
    (hm : ∀ i j : ℕ, U₁^i*V₁^j - z^(i+2*j)*(U₀^i*V₀^j) ∈ weightIdeal U₀ V₀ (i+2*j+1))
    (l : ℕ) (f₀ f₁ : R) (c₀ c₁ : ℕ → R) (hf : f₀ = k*f₁)
    (hf₀ : f₀ - homogeneousWeightLift U₀ V₀ l c₀ ∈ weightIdeal U₀ V₀ (l+1))
    (hf₁ : f₁ - homogeneousWeightLift U₁ V₁ l c₁ ∈ weightIdeal U₁ V₁ (l+1)) :
    ∀ j : ℕ, 2*j ≤ l →
      Ideal.Quotient.mk (pairIdeal U₀ V₀) (c₀ j) =
        Ideal.Quotient.mk (pairIdeal U₀ V₀) (k*z^l*c₁ j) := by
  have h₁ : f₁ - homogeneousWeightLift U₁ V₁ l c₁ ∈ weightIdeal U₀ V₀ (l+1) :=
    hI (l+1) ▸ hf₁
  have h₂ := whole_weighted_lift_overlap_scale U₀ V₀ U₁ V₁ z hm l c₁
  have hadd := (weightIdeal U₀ V₀ (l+1)).add_mem h₁ h₂
  have h₃ : f₁ - z^l * homogeneousWeightLift U₀ V₀ l c₁ ∈ weightIdeal U₀ V₀ (l+1) := by
    convert hadd using 1
    ring
  have h₄ : f₀ - homogeneousWeightLift U₀ V₀ l (fun j => k*z^l*c₁ j) ∈ weightIdeal U₀ V₀ (l+1) := by
    rw [hf,homogeneousWeightLift_mul_coeff]
    convert (weightIdeal U₀ V₀ (l+1)).mul_mem_left k h₃ using 1
    ring
  exact actual_weighted_representatives_have_same_residue U₀ V₀ hV hU l f₀ c₀ _ hf₀ h₄

end EPIPaperI.CobleWeightedActualCoefficientClasses
