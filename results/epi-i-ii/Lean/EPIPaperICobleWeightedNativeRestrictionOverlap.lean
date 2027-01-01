import EPIPaperICobleWeightedIndependentUnitOverlap
import EPIPaperICobleWeightedPowerSeriesReadback

/-! Restrict original local weighted representatives to a common
actual affine coefficient ring and compare two principal generators
of the same ideal by their genuine unit ratio. -/
noncomputable section
namespace EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedPowerSeriesReadback
set_option autoImplicit false
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {T : Type w} [CommRing T]

theorem regular_equal_principal_generators_unit_ratio (a b : R) (ha : IsLeftRegular a)
    (h : Ideal.span (Set.singleton b) = Ideal.span (Set.singleton a)) :
    ∃ q : R, IsUnit q ∧ b = q*a := by
  have hb : b ∈ Ideal.span (Set.singleton a) := h ▸ Ideal.mem_span_singleton_self b
  have ha' : a ∈ Ideal.span (Set.singleton b) := h.symm ▸ Ideal.mem_span_singleton_self a
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp ha'
  have he : a*(r*q) = a*1 := by
    calc
      _ = r*(q*a) := by ring
      _ = r*b := congrArg (r * ·) hq
      _ = a := hr
      _ = _ := (mul_one a).symm
  have hunit : r*q = 1 := ha he
  exact ⟨q,isUnit_iff_exists_inv'.mpr ⟨r,hunit⟩,hq.symm⟩

theorem weight_ideal_map_mem (f : R →+* S) (U V a : R) (l : ℕ)
    (ha : a ∈ weightIdeal U V l) : f a ∈ weightIdeal (f U) (f V) l := by
  have h : weightIdeal U V l ≤ (weightIdeal (f U) (f V) l).comap f := by
    change Ideal.span (weightMonomials U V l) ≤ _
    apply Ideal.span_le.mpr
    rintro x ⟨i,j,hij,rfl⟩
    change f (U^i*V^j) ∈ weightIdeal (f U) (f V) l
    rw [map_mul,map_pow,map_pow]
    exact weight_monomial (f U) (f V) l i j hij
  exact h ha

theorem weight_representative_map (f : R →+* S) (U V a : R) (l : ℕ) (c : ℕ → R)
    (h : a - homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1)) :
    f a - homogeneousWeightLift (f U) (f V) l (fun j => f (c j)) ∈
      weightIdeal (f U) (f V) (l+1) := by
  have h' := weight_ideal_map_mem f U V _ (l+1) h
  simpa only [map_sub,homogeneousWeightLift_map] using h'

theorem weighted_residue_restriction_overlap_two_unit_factors
    (f : R →+* T) (g : S →+* T) (U₀ V₀ a : R) (U₁ V₁ b : S)
    (alpha gamma k : T) (halpha : IsUnit alpha) (hgamma : IsUnit gamma)
    (hU : g U₁ = alpha*f U₀) (hV : g V₁ = gamma*f V₀)
    (hRegV : IsLeftRegular (f V₀))
    (hRegU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton (f V₀))) (f U₀)))
    (l : ℕ) (c₀ : ℕ → R) (c₁ : ℕ → S)
    (h0 : a - homogeneousWeightLift U₀ V₀ l c₀ ∈ weightIdeal U₀ V₀ (l+1))
    (h1 : b - homogeneousWeightLift U₁ V₁ l c₁ ∈ weightIdeal U₁ V₁ (l+1))
    (hFactor : f a = k*g b) :
    ∀ j : ℕ, 2*j ≤ l →
      Ideal.Quotient.mk (pairIdeal (f U₀) (f V₀)) (f (c₀ j)) =
        Ideal.Quotient.mk (pairIdeal (f U₀) (f V₀))
          (k*(alpha^(l-2*j)*gamma^j)*g (c₁ j)) := by
  have ha := weight_representative_map f U₀ V₀ a l c₀ h0
  have hb := weight_representative_map g U₁ V₁ b l c₁ h1
  rw [hU,hV] at hb
  exact weighted_residue_vector_overlap_independent_unit_factors (f U₀) (f V₀)
    alpha gamma k halpha hgamma hRegV hRegU l (f a) (g b)
    (fun j => f (c₀ j)) (fun j => g (c₁ j)) hFactor ha hb

end EPIPaperI.CobleWeightedActualCoefficientClasses
