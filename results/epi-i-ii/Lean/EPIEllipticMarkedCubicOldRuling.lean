import EPIEllipticMarkedCubicOldCubics

/-! Two homogeneous cubics give the parameter on the old component. Their end derivatives are read only up to two independent frame scalars. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries K}
  (b : RawContacts δ R)

structure OldRuling (b : RawContacts δ R) where
  X : BinaryForm K 3
  Y : BinaryForm K 3
  start : value X 0 1 = 0 ∧ value Y 0 1 = 0
  finish : value X 1 0 = 0 ∧ value Y 1 0 = 0
  left : ∃ a : K, a ≠ 0 ∧ term X 1 = a*b.f b.x ∧ term Y 1 = a*b.f b.y
  right : ∃ a : K, a ≠ 0 ∧ term X 2 = a*b.g b.x ∧ term Y 2 = a*b.g b.y
  origin : K
  unit : origin ≠ 0
  zero : value X origin 1 = 0

variable {b} (p : OldRuling b)

theorem OldRuling.coefficients :
    term p.X 1 + term p.X 2*p.origin = 0 := by
  have h := p.zero
  rw [middle_terms p.X p.start.1 p.finish.1] at h
  exact (mul_eq_zero.mp (show (term p.X 1+term p.X 2*p.origin)*p.origin = 0 from by
    linear_combination h)).resolve_right p.unit

theorem OldRuling.evaluate (z : K) :
    value p.X z 1 = term p.X 1*z + term p.X 2*z^2 ∧
    value p.Y z 1 = term p.Y 1*z + term p.Y 2*z^2 :=
  ⟨middle_terms _ p.start.1 p.finish.1 _, middle_terms _ p.start.2 p.finish.2 _⟩

end
end EPI.Elliptic.MarkedCubic
