import EPI.CuspCheck
import EPI.CuspResidual

/-! The certified sequence of row operations proves exact valuation two for any lift of the sample with the prescribed two digits. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

theorem check_sound (n : ℕ) {M : Matrix (Fin (n+2)) (Fin (n+2)) O}
    {D : Matrix (Fin (n+2)) (Fin (n+2)) Digit} (x : M.map second = D.map readDigit)
    (h : check n D = true) : ExactTwo M.det := by
  induction n with
  | zero => exact final_order (x.trans (final_congr h))
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    refine ExactTwo.pivot (ih ?_ h.2) (good_unit h.1 (congrFun (congrFun x 0) 0))
    rw [read_step,step_map,x]

theorem exact_two {M : Matrix (Fin 55) (Fin 55) O} (h : M.map second = sample) :
    ExactTwo M.det :=
  check_sound 53 (h.trans (read_map _).symm) verified

end
end EPI.Incidence.Coble.Cusp
