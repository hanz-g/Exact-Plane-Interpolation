import EPIEllipticMarkedCubicJetBridge
import EPIEllipticMarkedCubicFrameTransport

/-! Remove the two contacts from the horizontal cubic. The two values of the residual line are its first jets and the third zero is exactly the chosen origin. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]
variable {u x y : R}
variable (p : OldJets (K := K) u x y)

def OldJets.residual : BinaryForm K 1 := interpolate (endTerm p.X)

theorem OldJets.factor (z w : K) :
    value p.X z w = z*w * linearValue p.residual z w := by
  have a : value p.X 0 1 = 0 := (p.read false).1.1
  have b : value p.X 1 0 = 0 := (p.read true).1.1
  simp [cubic_value] at a b
  rw [cubic_value,a,b,residual,evaluate_interpolate]
  change _ = z*w*(term p.X 2*z + term p.X 1*w)
  ring

theorem OldJets.own_root : rootPoint (endTerm p.X) = p.origin := by
  have h := p.zero
  rw [p.factor,mul_one] at h
  have e := linear_root.mp ((mul_eq_zero.mp h).resolve_left p.unit)
  rw [residual,ends_interpolate] at e
  rw [rootPoint,e,neg_div,neg_neg,mul_div_cancel_left₀ _ (p.horizontal true)]

theorem OldJets.zeros (z w : K) :
    value p.X z w = 0 ↔ z = 0 ∨ w = 0 ∨ z = p.origin*w := by
  have e := p.own_root
  unfold rootPoint at e
  have r : term p.X 1 = -(term p.X 2*p.origin) := by
    rw [neg_eq_iff_eq_neg,div_eq_iff (p.horizontal true)] at e
    rw [mul_comm,← neg_mul]
    exact e
  rw [p.factor,residual,evaluate_interpolate,mul_eq_zero,mul_eq_zero,or_assoc]
  change _ ∨ _ ∨ term p.X 2*z + term p.X 1*w = 0 ↔ _
  rw [r,neg_mul,← sub_eq_add_neg,mul_assoc,← mul_sub,mul_eq_zero,
    or_iff_right (show term p.X 2 ≠ 0 from p.horizontal true),sub_eq_zero]

end
end EPI.Elliptic.MarkedCubic
