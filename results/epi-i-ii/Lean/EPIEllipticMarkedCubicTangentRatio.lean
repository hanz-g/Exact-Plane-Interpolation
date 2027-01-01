import EPIEllipticMarkedCubicFixedRatio
import EPIEllipticMarkedCubicContactLinearForms

/-! The ratio giving the label is exactly the ratio of the two tangent lines at the contracted node, in the original coordinates. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable (δ : Fin 6 → PowerSeries K) (l : IsUnit (δ 5))
variable {δ} (b : RawContacts δ R)
variable (Z U V : PowerSeries K)

theorem RawContacts.on_tangents (l : IsUnit (δ 5)) :
    let g := b.axes l
    let v := (b.commonUnit l).val
    g.second Z U V = v * b.linearForm Z U V (b.f b.y / b.f b.x) ∧
    g.first Z U + g.second Z U V = v * b.linearForm Z U V (b.g b.y / b.g b.x) := by
  obtain ⟨p,r⟩ := b.on_coordinates Z U V l
  have k : (b.centered l).difference.val =
      C ((b.centered l).slope₀ - (b.centered l).slope₁) := rfl
  obtain ⟨f,g⟩ := b.slopes l
  dsimp only
  rw [p,r,k,map_sub,f,g]
  refine ⟨rfl,?_⟩
  unfold linearForm
  ring

def RawContacts.TangentLabel (a : K) : Prop :=
  let L := fun j : R →+* K => constantCoeff (b.linearForm Z U V (j b.y / j b.x))
  L b.g ≠ 0 ∧ L b.f = a * L b.g

theorem RawContacts.label_iff (l : IsUnit (δ 5)) (a : K) :
    (b.axes l).Label Z U V a ↔ b.TangentLabel Z U V a := by
  obtain ⟨s,t⟩ := b.on_tangents Z U V l
  have v := ((b.commonUnit l).isUnit.map constantCoeff).ne_zero
  unfold Axes.Label TangentLabel
  dsimp only
  rw [t,s,map_mul,map_mul,mul_ne_zero_iff,and_iff_right v,mul_left_comm a,
    mul_right_inj' v]

end
end EPI.Elliptic.MarkedCubic
