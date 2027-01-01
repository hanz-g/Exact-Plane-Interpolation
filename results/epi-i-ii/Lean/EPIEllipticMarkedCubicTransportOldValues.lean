import EPIEllipticMarkedCubicOldResidualLine
import EPIEllipticMarkedCubicOldClassTransport

/-! A signed change of frames transfers nonvanishing at each seam. A zero of the transported linear form is its unique old coordinate. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Elliptic
variable {e : Fld →+* K}
open FastCurve EPI.Mixed
open Finset
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
variable {a b : Bool → K}

theorem Matches.nonzero {D : Coble.Div} (h : Matches e D a b) (i : Bool) :
    a i ≠ 0 ↔ b i ≠ 0 := by
  obtain ⟨c,t⟩ := h
  have k := congrArg (· = (0:K)) (t i)
  simp only [mul_eq_zero,or_iff_left (oldFrame_ne e _ _ i),or_iff_left (bridgeFrame_ne e _ i),
    or_iff_right c.ne_zero] at k
  exact not_congr (iff_of_eq k)

theorem root_of_linear {q : BinaryForm K 1} {z : K} (h : linearValue q z 1 = 0)
    (u : endpoint q true ≠ 0) : z = rootPoint (endpoint q) := by
  rw [rootPoint,linear_root.mp h,neg_div,neg_neg,mul_div_cancel_left₀ _ u]

end
end EPI.Elliptic.MarkedCubic
