import EPI.IncidenceSchur
import EPI.IncidenceFactor

/-! The two signed determinants and the unique characteristic-zero point in the indicated residue class. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

/-- The augmented Jacobian includes the eleven new orbit rows. -/
theorem jac_start_det : (jac start).det = entry 5 0 := by
  have e := congrArg Matrix.det factor
  rw [Matrix.det_mul,lower_det,upper_det,one_mul,Matrix.det_permute,pivot] at e
  change entry 8 0 = ((-1 : ℤ) : k) * _ at e
  rw [Int.cast_neg,Int.cast_one,neg_one_mul] at e
  exact (neg_eq_iff_eq_neg.mp e.symm).trans (by rfl)

theorem jac_start_unit : IsUnit (jac start).det := by
  rw [jac_start_det]
  exact isUnit_iff_exists.mpr ⟨entry 8 0,rfl,rfl⟩

/-- With coefficient columns first, exactly the signed value quoted in
the paper for the system with the partners eliminated. -/
theorem original_det : (reduced start).det = entry 1 2 := by
  apply partner_unit.mul_right_inj.mp
  rw [← jac_det partner_unit,jac_start_det,partner_det]
  rfl

theorem original_unit : IsUnit (reduced start).det := by
  have h := jac_start_unit
  rw [jac_det partner_unit,IsUnit.mul_iff] at h
  exact h.2

theorem hensel :
    ∃ y, value system y = 0 ∧ red ∘ y = start ∧ high ∘ y = seed (ZMod (13^20)) ∧
    (∀ z, value system z = 0 → red ∘ z = start → z = y) ∧
    (∀ u, jac y *ᵥ u = 0 → u = 0) := by
  obtain ⟨B,b⟩ := lift_inverse jac_start_unit
  obtain ⟨y,j,r,h,w⟩ := b.hensel complete seed_first (by decide : 1 ≤ 20)
    twenty (by rw [seed_high]; exact residual)
  exact ⟨y,j,r,h.trans seed_high,w,fun _ => b.regular complete r r⟩

end Marked

end
end EPI.Incidence
