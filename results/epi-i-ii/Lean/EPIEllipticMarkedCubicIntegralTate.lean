import EPIEllipticMarkedCubicOrientedChange
import EPIEllipticMarkedCubicChangeUniformizer
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant

/-! The analytic Tate equation has an integral model with exactly the prescribed nodal special equation. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem lift_small {z : L} (h : ‖z‖ < 1) :
    ∃ r : PS, includePS K r = z ∧ constantCoeff r = 0 := by
  have t := h.le
  rw [Valued.toNormedField.norm_le_one_iff,LaurentSeries.val_le_one_iff_eq_coe] at t
  obtain ⟨x,e⟩ := t
  change includePS K x = z at e
  refine ⟨x,e,?_⟩
  have a := same_start x 0 (by rw [map_zero,sub_zero,e];exact h)
  rwa [map_zero] at a

theorem integral_tate :
    ∃ B : WeierstrassCurve PS, AtNode B ∧ B.map (includePS K) = tateCurveAt q hq := by
  obtain ⟨r,e,l⟩ := lift_small ((norm_tateCurveA₄_le (q:L) hq).trans_lt hq)
  obtain ⟨s,f,m⟩ := lift_small (show ‖tateCurveA₆ (q:L) hq‖ < 1 by rw [norm_tateCurveA₆];exact hq)
  refine ⟨⟨1,0,0,r,s⟩,?_,?_⟩
  · unfold AtNode
    ext <;> simp [nodal,l,m]
  · ext <;> simp [e,f]

end
end EPI.Elliptic.MarkedCubic
