import EPIPaperICobleWeightedNativeRestrictionOverlap

/-! Transport a weighted representative to a common regular pair
using the actual unit factors of both equations. This is the
representation statement needed before comparing the two true
section coefficients. -/
noncomputable section
namespace EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

theorem weight_representative_map_to_common_pair
    (f : R →+* S) (U V a : R) (u w alpha gamma : S)
    (ha : IsUnit alpha) (hg : IsUnit gamma)
    (hu : f U = alpha*u) (hw : f V = gamma*w) (l : ℕ) (c : ℕ → R)
    (h : a - homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1)) :
    f a - homogeneousWeightLift u w l
      (fun k => alpha^(l-2*k)*gamma^k*f (c k)) ∈ weightIdeal u w (l+1) := by
  have h' := weight_representative_map f U V a l c h
  rw [hu,hw] at h'
  have hI : weightIdeal (alpha*u) (gamma*w) (l+1) = weightIdeal u w (l+1) := by
    simpa only [zero_mul,add_zero] using admissible_weight_lift_eq u w alpha 0 gamma ha hg (l+1)
  rw [homogeneousWeightLift_two_independent_unit_factors,hI] at h'
  exact h'

theorem weighted_common_pair_compare_representatives
    (u w k a b : S) (hV : IsLeftRegular w)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton w)) u))
    (l : ℕ) (c d : ℕ → S) (h : a = k*b)
    (hc : a - homogeneousWeightLift u w l c ∈ weightIdeal u w (l+1))
    (hd : b - homogeneousWeightLift u w l d ∈ weightIdeal u w (l+1)) :
    ∀ j : ℕ, 2*j ≤ l →
      Ideal.Quotient.mk (pairIdeal u w) (c j) =
        Ideal.Quotient.mk (pairIdeal u w) (k*d j) := by
  have hd' : a - homogeneousWeightLift u w l (fun j => k*d j) ∈ weightIdeal u w (l+1) := by
    rw [h,homogeneousWeightLift_mul_coeff]
    convert (weightIdeal u w (l+1)).mul_mem_left k hd using 1
    ring
  exact actual_weighted_representatives_have_same_residue u w hV hU l a c _ hc hd'

end EPIPaperI.CobleWeightedActualCoefficientClasses
