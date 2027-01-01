import EPIEllipticMarkedCubicNodalLift
import EPIEllipticBinaryRamifiedContinuity

/-! Unit norm is equivalent to coming from a power series unit, and an error of norm below one leaves the constant coefficient unchanged. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable {q p : (LaurentSeries K)ˣ} {x y : LaurentSeries K} (hq : ‖(q:LaurentSeries K)‖ < 1)

theorem lift_unit (u : Lˣ) (h : ‖(u : L)‖ = 1) :
    ∃ w : PSˣ, point w = u := by
  have a := h.le
  have b : ‖(↑(u⁻¹) : L)‖ ≤ 1 := by rw [Units.val_inv_eq_inv_val,norm_inv,h,inv_one]
  rw [Valued.toNormedField.norm_le_one_iff,LaurentSeries.val_le_one_iff_eq_coe] at a b
  obtain ⟨s,r⟩ := a
  obtain ⟨t,k⟩ := b
  have l : s * t = 1 := by
    apply (show Function.Injective (includePS K) from IsFractionRing.injective _ _)
    rw [map_mul,map_one]
    change includePS K s = (u:L) at r
    change includePS K t = (↑(u⁻¹):L) at k
    rw [r,k,Units.mul_inv]
  exact ⟨⟨s,t,l,(mul_comm t s).trans l⟩,Units.ext r⟩

theorem same_start (s t : PS) (h : ‖includePS K s - includePS K t‖ < 1) :
    constantCoeff s = constantCoeff t := by
  by_contra n
  have z : IsUnit (s-t) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [map_sub];exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr n))
  have e : ‖(point z.unit).val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr (v_point _)
  rw [← map_sub] at h
  exact h.ne e

end
end EPI.Elliptic.MarkedCubic
