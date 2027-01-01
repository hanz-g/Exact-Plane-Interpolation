import EPIEllipticMarkedCubicTangentTransform

/-! Base-defined linear changes preserve independence of the two contact vectors. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable {W} (c : Contacts W R)

omit [IsDomain R] in
theorem Contacts.independent (w : VariableChange P) :
    let m := w.map c.φ
    c.f (xChange m 0 c.x) * c.g (yChange m 0 c.x c.y) ≠
      c.g (xChange m 0 c.x) * c.f (yChange m 0 c.x c.y) := by
  dsimp only
  have h : constantCoeff w.u.val ≠ 0 := (w.u.isUnit.map constantCoeff).ne_zero
  have f : (w.map c.φ).u.val = c.φ w.u.val := rfl
  have g : (w.map c.φ).s = c.φ w.s := rfl
  simp only [xChange,yChange,mul_zero,add_zero,f,g,map_mul,map_pow,map_add,
    c.first_base,c.last_base]
  intro a
  apply (mul_ne_zero (pow_ne_zero 5 h) (sub_ne_zero.mpr c.distinct))
  linear_combination a

end
end EPI.Elliptic.MarkedCubic
