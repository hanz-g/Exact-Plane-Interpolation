import EPIPaperICriticalRelativeReesModelToCut
import EPIPaperICriticalOriginalReesShearHasseReflection
import EPIPaperICriticalOriginalRelativeMarkedHassePower

/-! Calibrate the coordinate proof on the original full-DVR modelBasePoly
of either native marked Rees chart. The actual original arc does not change.
The quotient/cut-localization transport and global geometry are separate. -/
namespace EPIPaperI.CriticalOriginalRelativeExceptionalPowerToHasse
open MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalOriginalReesShearHasseReflection
open EPIPaperI.CriticalOriginalRelativeMarkedHassePower

set_option autoImplicit false
noncomputable section
variable {k : Type*} [Field k]

theorem original_modelBasePoly_is_same_shift_then_shear (p : Marks k)
    (i : Fin 10) (a : Fin 2) :
    modelBasePoly p i a = (shear a).comp (shiftToMarkedOrigin (markCoordinate (p i))) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change modelBasePoly p i a (C c) =
      shear a (shiftToMarkedOrigin (markCoordinate (p i)) (C c))
    simp only [modelBasePoly_C, shiftToMarkedOrigin, shear, eval₂Hom_C]
  · intro d
    change modelBasePoly p i a (X d) =
      shear a (shiftToMarkedOrigin (markCoordinate (p i)) (X d))
    simp only [shiftToMarkedOrigin, eval₂Hom_X', map_add, shear, eval₂Hom_C]
    apply (sub_eq_iff_eq_add).mp
    have h := modelBasePoly_axis p i a d
    rw [axis, map_sub, modelBasePoly_C] at h
    exact h

theorem original_model_exceptional_power_forces_same_mark_power (p : Marks k)
    (i : Fin 10) (a : Fin 2) (n : ℕ) (F : Plane k)
    (h : modelBasePoly p i a F ∈
      (Ideal.span ({X (0 : Fin 2)} : Set (Plane k))) ^ n) :
    F ∈ (mark p i) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  apply (original_mark_power_iff_same_shifted_hasse p i n F).mpr
  apply shear_power_forces_low_vanishing a n
  have he := RingHom.congr_fun (original_modelBasePoly_is_same_shift_then_shear p i a) F
  change modelBasePoly p i a F = shear a (shiftToMarkedOrigin (markCoordinate (p i)) F) at he
  rw [← he]
  exact h

end
end EPIPaperI.CriticalOriginalRelativeExceptionalPowerToHasse
