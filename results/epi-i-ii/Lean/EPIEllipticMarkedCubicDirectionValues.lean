import EPIEllipticMarkedCubicOldRuling

/-! The origin forces both horizontal tangent components to be nonzero. The same two independent vectors recover both slopes with no auxiliary frame. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries K}
  {b : RawContacts δ R} (p : OldRuling b)

include p in
theorem OldRuling.nonvertical : b.f b.x ≠ 0 ∧ b.g b.x ≠ 0 := by
  obtain ⟨a,u,x,_⟩ := p.left
  obtain ⟨d,v,y,_⟩ := p.right
  have e := p.coefficients
  rw [x,y] at e
  constructor
  · intro h
    rw [h,mul_zero,zero_add] at e
    have k := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.unit)).resolve_left v
    exact b.distinct (by rw [h,k,zero_mul,zero_mul])
  · intro h
    rw [h,mul_zero,zero_mul,add_zero] at e
    have k := (mul_eq_zero.mp e).resolve_left u
    exact b.distinct (by rw [h,k,zero_mul,zero_mul])

theorem OldRuling.end_derivatives :
    term p.X 1 ≠ 0 ∧
    b.f b.y / b.f b.x ≠ b.g b.y / b.g b.x ∧
    term p.Y 1 = (b.f b.y / b.f b.x) * term p.X 1 ∧
    term p.Y 2 = (b.g b.y / b.g b.x) * term p.X 2 := by
  obtain ⟨a,u,x,r⟩ := p.left
  obtain ⟨d,_,y,s⟩ := p.right
  obtain ⟨f,g⟩ := p.nonvertical
  rw [x,r,y,s]
  refine ⟨mul_ne_zero u f,?_,?_,?_⟩
  · intro j
    have t := (div_eq_div_iff f g).mp j
    exact b.distinct (by rw [mul_comm,mul_comm (b.g b.x),t])
  · rw [mul_left_comm,div_mul_cancel₀ _ f]
  · rw [mul_left_comm,div_mul_cancel₀ _ g]

end
end EPI.Elliptic.MarkedCubic
