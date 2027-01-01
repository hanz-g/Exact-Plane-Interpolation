import EPI.IncidenceDescent
import EPI.Hensel
import EPI.PeriodSelected

/-! The period is the actual lifted coefficient divided by eight. Its residue and its infinite order are conclusions. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

open EPI.Period

theorem unit8 : IsUnit (8 : ℤ_[13]) := by
  apply EPI.PadicLift.unit_iff.mp
  unfold EPI.PadicLift.red
  rw [map_ofNat]
  decide

/-- The p-adic unit represented by the monomial ratio of the two endpoints. -/
def period : ℤ_[13] := coeff 0 * (↑unit8.unit⁻¹ : ℤ_[13])

theorem scale : period * 8 = coeff 0 := by
  change coeff 0 * (↑unit8.unit⁻¹ : ℤ_[13]) * ↑unit8.unit = _
  rw [mul_assoc,Units.inv_mul, mul_one]

theorem first_digit : PadicInt.toZMod period = 9 := by
  have h := congrArg PadicInt.toZMod scale
  rw [map_mul,map_ofNat,coeff_reduced] at h
  have u : IsUnit (8 : ZMod 13) := by
    have z := unit8.map PadicInt.toZMod
    rwa [map_ofNat] at z
  exact u.mul_left_inj.mp (h.trans (by rfl))

theorem unit_period : IsUnit period :=
  EPI.PadicLift.unit_iff.mp (by rw [EPI.PadicLift.red,first_digit]; decide)

theorem digit20 :
    PadicInt.toZModPow 20 period = (Residue.sample : ZMod (13^20)) := by
  have h := congrArg (PadicInt.toZModPow 20) scale
  rw [map_mul,map_ofNat,coeff_twenty] at h
  have u : IsUnit (8 : ZMod (13^20)) := by
    have z := unit8.map (PadicInt.toZModPow 20)
    rwa [map_ofNat] at z
  exact u.mul_left_inj.mp (h.trans (by rfl))

def w : ℚ_[13] := period

theorem w_formula : w = (coeff 0 : ℚ_[13]) / 8 := by
  apply (eq_div_iff (by norm_num : (8 : ℚ_[13]) ≠ 0)).mpr
  have h := congrArg PadicInt.Coe.ringHom scale
  rw [map_mul,map_ofNat] at h
  exact h

def place : Place ℤ_[13] ℚ_[13] w where
  ι := PadicInt.Coe.ringHom
  inj := fun _ _ h => PadicInt.coe_inj.mp h
  f := PadicInt.toZModPow 20
  x := period
  y := ↑unit_period.unit⁻¹
  unit := unit_period.unit.mul_inv
  lift := rfl
  reduced := digit20

theorem infinite_order (n : ℕ) (a : 0 < n) : w^n ≠ 1 := place.infinite a

open EPI.Tail EPI.Moment.Rotation

variable {d m : ℕ}

theorem selected (s : Strip d m) (l : 8184 ≤ m) :
    ∃ r : Model d m, r.Ranks ∧ Clean w d m r.b := place.selected s l

theorem strip_exact (s : Strip d m) (t : 8184 ≤ m → Transfer w d m)
    (K : Type*) [Field K] [CharZero K] :
    BiranII.genericExact K (fun _ : Fin 10 => m) (d+1) := place.exact s t K

end Marked

end
end EPI.Incidence
