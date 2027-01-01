import EPIEllipticMarkedCubicDirectionValues

/-! The quotient of tangent forms on the old binary cubics is exactly the coordinate divided by that of the origin. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries K}
  {b : RawContacts δ R} (p : OldRuling b)

def OldRuling.line (j : R →+* K) (z : K) :=
  value p.Y z 1 - (j b.y / j b.x)*value p.X z 1

theorem OldRuling.line_values (z : K) :
    let m := b.f b.y / b.f b.x - b.g b.y / b.g b.x
    p.line b.g z = m * term p.X 1 * z ∧
    p.line b.f z = -m * term p.X 2 * z^2 := by
  obtain ⟨_,_,a,d⟩ := p.end_derivatives
  obtain ⟨x,y⟩ := p.evaluate z
  unfold line
  rw [x,y,a,d]
  constructor <;> ring

theorem OldRuling.ratio {z : K} (h : z ≠ 0) :
    p.line b.g z ≠ 0 ∧ p.line b.f z = (z/p.origin)*p.line b.g z := by
  obtain ⟨u,v,_⟩ := p.end_derivatives
  obtain ⟨x,y⟩ := p.line_values z
  rw [x,y]
  refine ⟨mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr v) u) h,?_⟩
  apply mul_right_cancel₀ p.unit
  rw [mul_right_comm (z/p.origin),div_mul_cancel₀ _ p.unit]
  linear_combination -(b.f b.y / b.f b.x - b.g b.y / b.g b.x)*z^2*p.coefficients

end
end EPI.Elliptic.MarkedCubic
