import EPIActualFieldPointOpenPullbackCoeff

/-! Apply the fixed field residue to the calibrated physical
target-times-normal power. The common old scalar is a genuine unit,
so the inverse is preserved even though the old ring is not a field. -/
noncomputable section
namespace EPI.ActualFieldPointRestrictScalar
set_option autoImplicit false
universe u

theorem exact_calibrated_weighted_contact_scalar
    {R S K : Type u} [CommRing R] [CommRing S] [Field K]
    (η : R→+*K) (p : S→+*R) (α C : S) (b : Sˣ) (H c : K)
    (q k : ℕ) (hb : (↑b : S)=α*C^2)
    (hα : η (p α)=H^6) (hC : η (p C)=c) :
    η ((p α)^q * (p (↑b⁻¹ : S))^k) =
      (H^6)^q * ((H^6*c^2)⁻¹)^k := by
  have h : (η.comp p) (↑b : S)=H^6*c^2 := by
    rw [hb,map_mul,map_pow]
    exact congrArg₂ (·*·) hα (congrArg (·^2) hC)
  have hi : η (p (↑b⁻¹ : S))=(H^6*c^2)⁻¹ :=
    (actual_field_ringHom_unit_inv (η.comp p) b).trans (congrArg (·⁻¹) h)
  rw [map_mul,map_pow,map_pow,hα,hi]

end EPI.ActualFieldPointRestrictScalar
