import EPIEllipticMarkedCubicContactIndependence

/-! The original bridge with the two contact readings supplies its own normalized chart. Neither a nodal equation nor distinct slopes have to be supplied separately. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable {W} (c : Contacts W R)

def Contacts.change (w : VariableChange P) (r : w.r = 0) (t : w.t = 0) :
    Contacts (w • W) R where
  φ := c.φ
  u := c.u
  t := c.t
  prime := c.prime
  reduced := c.reduced
  base := c.base
  x := xChange ((w⁻¹).map c.φ) 0 c.x
  y := yChange ((w⁻¹).map c.φ) 0 c.x c.y
  eqn := by
    have r' : (w.map c.φ).r = 0 := by change c.φ w.r = _;rw [r,map_zero]
    have t' : (w.map c.φ).t = 0 := by change c.φ w.t = _;rw [t,map_zero]
    have eq : (w⁻¹).map c.φ = (w.map c.φ)⁻¹ := map_inv (VariableChange.mapHom c.φ) w
    rw [← map_variableChange,eq]
    exact tangent_affine _ _ _ _ _ c.eqn r' t'
  f := c.f
  g := c.g
  bridge := c.bridge
  old := c.old
  distinct := c.independent w⁻¹
  first_base := c.first_base
  last_base := c.last_base

include c in
theorem Contacts.order : OrderTwo W.Δ := by
  have h := (c.change c.normalize rfl rfl).toBridgeChart.order c.normal
  obtain ⟨v,e⟩ := h
  rw [variableChange_Δ] at e
  refine ⟨c.normalize.u^12*v,?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,← mul_assoc,mul_comm (X^2),mul_assoc,
    ← e,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]

end
end EPI.Elliptic.MarkedCubic
