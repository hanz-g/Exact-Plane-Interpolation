import EPIEllipticMarkedCubicOrderedSlopes

/-! Shearing by the first slope and scaling by the difference gives the ordered nodal equation on the special fiber. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable {W} (c : Contacts W R)

def Contacts.difference : Pˣ :=
  Units.map (C : K →+* P).toMonoidHom (Units.mk0 (c.slope₀-c.slope₁)
    (sub_ne_zero.mpr c.slopes.2.2.1))

def Contacts.normalize : VariableChange P := ⟨c.difference,0,C c.slope₀,0⟩

theorem Contacts.difference_start :
    constantCoeff c.difference.val = c.slope₀-c.slope₁ := constantCoeff_C _

theorem Contacts.normal : AtNode (c.normalize • W) := by
  obtain ⟨_,_,_,h₁,h₂⟩ := c.slopes
  have l := X_dvd_iff.mp c.center
  have a := X_dvd_iff.mp c.singular.1
  have b := X_dvd_iff.mp c.singular.2
  have v : constantCoeff (↑c.difference⁻¹ : P) * (c.slope₀-c.slope₁) = 1 := by
    rw [← c.difference_start,← map_mul,Units.inv_mul,map_one]
  unfold AtNode
  ext <;> simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,normalize,nodal,map_add,map_sub,
    map_mul,map_pow,map_ofNat,constantCoeff_C,h₁,a,b,l,zero_mul,mul_zero,sub_zero,
    add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),h₂,v]

end
end EPI.Elliptic.MarkedCubic
