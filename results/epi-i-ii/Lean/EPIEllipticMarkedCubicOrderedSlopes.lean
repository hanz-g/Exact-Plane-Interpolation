import EPIEllipticMarkedCubicContactQuadratics

/-! The order of the two contacts selects the normalizing shear and its nonzero scale. No field extension for splitting the two tangents is needed. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable {W} (c : Contacts W R)

def Contacts.slope₀ : K := c.f c.y / c.f c.x
def Contacts.slope₁ : K := c.g c.y / c.g c.x

theorem Contacts.slopes :
    c.f c.x ≠ 0 ∧ c.g c.x ≠ 0 ∧ c.slope₀ ≠ c.slope₁ ∧
    constantCoeff W.a₁ + 2*c.slope₀ = c.slope₀-c.slope₁ ∧
    constantCoeff W.a₂ - c.slope₀*constantCoeff W.a₁ - c.slope₀^2 = 0 := by
  have p := c.tangent c.f c.first_base c.bridge.1 c.old.1
  have q := c.tangent c.g c.last_base c.bridge.2 c.old.2
  obtain ⟨a,b⟩ := contact_slope p (by by_contra! h;exact c.distinct (by rw [h.1,h.2,zero_mul,mul_zero]))
  obtain ⟨d,e⟩ := contact_slope q (by by_contra! h;exact c.distinct (by rw [h.1,h.2,mul_zero,zero_mul]))
  have v : c.slope₀ ≠ c.slope₁ := by
    intro j
    have r := (div_eq_div_iff a d).mp j
    exact c.distinct (by rw [mul_comm,mul_comm (c.g c.x),r])
  change c.slope₀^2 + _ * c.slope₀ = _ at b
  change c.slope₁^2 + _ * c.slope₁ = _ at e
  refine ⟨a,d,v,?_,?_⟩
  · apply mul_left_cancel₀ (sub_ne_zero.mpr v)
    linear_combination b - e
  · linear_combination -b

end
end EPI.Elliptic.MarkedCubic
