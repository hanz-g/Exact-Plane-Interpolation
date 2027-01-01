import EPIEllipticMarkedCubicAutomaticNode

/-! The normalizing axes have an explicit expression in terms of the two old tangent lines and a single common unit. -/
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
variable (Z U V : PowerSeries K)

def RawContacts.linearForm (a : K) : P :=
  V-b.s*Z - C a*(U-b.r*Z)

def RawContacts.commonUnit (l : IsUnit (δ 5)) : Pˣ :=
  ((b.centered l).difference)⁻¹ ^ 3 * l.unit

theorem RawContacts.on_coordinates (l : IsUnit (δ 5)) :
    let c := b.centered l
    (b.axes l).first Z U =
      c.difference.val * (b.commonUnit l).val * (U-b.r*Z) ∧
    (b.axes l).second Z U V =
      (b.commonUnit l).val * b.linearForm Z U V c.slope₀ := by
  have e (w : Pˣ) : w.val * ((↑w⁻¹:P)^3 * δ 5) = (↑w⁻¹:P)^2 * δ 5 := by
    rw [← mul_assoc,pow_succ',← mul_assoc,Units.mul_inv,one_mul]
  dsimp only
  have k : (b.centered l).difference.val * (b.commonUnit l).val =
      (↑(b.centered l).difference⁻¹:P)^2 * δ 5 := by
    rw [commonUnit,Units.val_mul,Units.val_pow_eq_pow_val,l.unit_spec,e]
  rw [k]
  simp only [Axes.first_eq,Axes.second_eq,xChange,yChange,axes,commonUnit,linearForm,
    Contacts.normalize,shift,toOrigin,VariableChange.inv_def,VariableChange.mul_def,
    Units.val_mul,Units.val_pow_eq_pow_val,mul_one,one_mul,Units.val_one,one_pow,
    mul_zero,add_zero,zero_add,l.unit_spec]
  constructor <;> ring

end
end EPI.Elliptic.MarkedCubic
