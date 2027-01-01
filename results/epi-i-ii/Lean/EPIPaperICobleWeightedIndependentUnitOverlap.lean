import EPIPaperICobleWeightedResidueVectorOverlap

/-! On cofinal actual affine charts the chosen generators of the same
two ambient invertible ideals differ by two independent units. The
weighted residue vector transports by each of these powers, without
assuming the special seam relation γ=α². -/
noncomputable section
namespace EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

theorem homogeneousWeightLift_two_independent_unit_factors
    (U V alpha gamma : R) (l : ℕ) (c : ℕ → R) :
    homogeneousWeightLift (alpha*U) (gamma*V) l c =
      homogeneousWeightLift U V l (fun j => alpha^(l-2*j)*gamma^j*c j) := by
  rw [homogeneousWeightLift_as_graph_sum,homogeneousWeightLift_as_graph_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_pow]
  ring

theorem weighted_residue_vector_overlap_independent_unit_factors
    (U V alpha gamma k : R) (halpha : IsUnit alpha) (hgamma : IsUnit gamma)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton V)) U))
    (l : ℕ) (f₀ f₁ : R) (c₀ c₁ : ℕ → R) (hf : f₀ = k*f₁)
    (h₀ : f₀ - homogeneousWeightLift U V l c₀ ∈ weightIdeal U V (l+1))
    (h₁ : f₁ - homogeneousWeightLift (alpha*U) (gamma*V) l c₁ ∈
      weightIdeal (alpha*U) (gamma*V) (l+1)) :
    ∀ j : ℕ, 2*j ≤ l →
      Ideal.Quotient.mk (pairIdeal U V) (c₀ j) =
        Ideal.Quotient.mk (pairIdeal U V) (k*(alpha^(l-2*j)*gamma^j)*c₁ j) := by
  have hI : weightIdeal (alpha*U) (gamma*V) (l+1) = weightIdeal U V (l+1) := by
    simpa only [zero_mul,add_zero] using
      admissible_weight_lift_eq U V alpha 0 gamma halpha hgamma (l+1)
  have h' : f₁ - homogeneousWeightLift U V l
      (fun j => alpha^(l-2*j)*gamma^j*c₁ j) ∈ weightIdeal U V (l+1) := by
    rw [← homogeneousWeightLift_two_independent_unit_factors]
    exact hI ▸ h₁
  have h'' : f₀ - homogeneousWeightLift U V l
      (fun j => k*(alpha^(l-2*j)*gamma^j)*c₁ j) ∈ weightIdeal U V (l+1) := by
    have hc : (fun j => k*(alpha^(l-2*j)*gamma^j)*c₁ j) =
        fun j => k*(alpha^(l-2*j)*gamma^j*c₁ j) := by
      funext j
      ring
    rw [hc,hf,homogeneousWeightLift_mul_coeff]
    convert (weightIdeal U V (l+1)).mul_mem_left k h' using 1
    ring
  exact actual_weighted_representatives_have_same_residue U V hV hU l f₀ c₀ _ h₀ h''

end EPIPaperI.CobleWeightedActualCoefficientClasses
