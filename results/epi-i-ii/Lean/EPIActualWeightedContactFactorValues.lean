import EPIActualWeightedContactScalar

/-! Exact separate physical factors at one true field residue.
The target scalar and inverse normal scalar use the same old
coefficient map and the actual unit α C². -/
noncomputable section
namespace EPI.ActualFieldPointRestrictScalar
set_option autoImplicit false
universe u

theorem exact_calibrated_weighted_contact_factor_values
    {R S K : Type u} [CommRing R] [CommRing S] [Field K]
    (η : R→+*K) (p : S→+*R) (ellR : R) (α C : S) (b : Sˣ) (ell H c : K)
    (q : ℕ) (hb : (↑b : S)=α*C^2)
    (hell : η ellR=ell) (hα : η (p α)=H^6) (hC : η (p C)=c) :
    η (ellR*(p α)^q)=ell*(H^6)^q ∧
      η (p (↑b⁻¹ : S))=(H^6*c^2)⁻¹ := by
  have h : (η.comp p) (↑b : S)=H^6*c^2 := by
    rw [hb,map_mul,map_pow]
    exact congrArg₂ (·*·) hα (congrArg (·^2) hC)
  refine ⟨?_,(actual_field_ringHom_unit_inv (η.comp p) b).trans (congrArg (·⁻¹) h)⟩
  rw [map_mul,map_pow,hell,hα]
end EPI.ActualFieldPointRestrictScalar
