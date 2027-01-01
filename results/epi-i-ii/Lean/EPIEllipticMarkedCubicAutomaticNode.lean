import EPIEllipticMarkedCubicRawContacts

/-! The two contact values select one ordered normalizing triangle on the primitive coefficients and supply the normalized chart. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable (δ : Fin 6 → PowerSeries K) (l : IsUnit (δ 5))
variable {δ} (b : RawContacts δ R)

def RawContacts.axes (l : IsUnit (δ 5)) : Axes P :=
  ⟨((b.centered l).normalize * b.shift)⁻¹,l.unit⟩

theorem RawContacts.normalize (l : IsUnit (δ 5)) :
    let E := (b.axes l).change⁻¹ • curve δ
    AtNode E ∧ Nonempty (BridgeChart E R) := by
  dsimp only [axes]
  rw [inv_inv,mul_smul]
  let c := b.centered l
  exact ⟨c.normal,⟨(c.change c.normalize rfl rfl).toBridgeChart⟩⟩

include b in
theorem RawContacts.order (l : IsUnit (δ 5)) : OrderTwo (curve δ).Δ := by
  have h := (b.centered l).order
  rw [variableChange_Δ] at h
  simpa only [shift,toOrigin,inv_one,Units.val_one,one_pow,one_mul] using h

end
end EPI.Elliptic.MarkedCubic
