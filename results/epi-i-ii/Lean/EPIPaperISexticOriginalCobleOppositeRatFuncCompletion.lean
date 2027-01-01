import EPIPaperISexticOriginalCobleOppositeFractionTransform
import EPIPaperISexticOriginalCobleOppositeP2LocalUniformizer

/-! The actual generic z-fibre K(z) maps into the Laurent coefficient
field of the same original marked completed fibre, sending z to
a²+ζ. Completed factors are not a second unrelated substitution. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open scoped nonZeroDivisors
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev CobleCompletedZFrac := FractionRing (PowerSeries K)
abbrev cobleCompletionInto : PowerSeries K →+* CobleCompletedZFrac K :=
  algebraMap (PowerSeries K) (CobleCompletedZFrac K)

private abbrev shiftToSeries (s : K) : Polynomial K →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.compRingHom (Polynomial.X + Polynomial.C s))

private theorem shiftToSeries_eval (s : K) :
    shiftToSeries K s =
      Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C s + PowerSeries.X) := by
  apply Polynomial.ringHom_ext
  · intro c
    change (((Polynomial.C c).comp (Polynomial.X + Polynomial.C s)) : PowerSeries K) =
      (Polynomial.C c).eval₂ PowerSeries.C (PowerSeries.C s + PowerSeries.X)
    rw [Polynomial.C_comp,Polynomial.coe_C,Polynomial.eval₂_C]
  · change (((Polynomial.X : Polynomial K).comp (Polynomial.X + Polynomial.C s)) : PowerSeries K) =
      (Polynomial.X : Polynomial K).eval₂ PowerSeries.C (PowerSeries.C s + PowerSeries.X)
    rw [Polynomial.X_comp,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,Polynomial.eval₂_X,add_comm]

private theorem shiftToSeries_injective (s : K) : Function.Injective (shiftToSeries K s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change ((p.comp (Polynomial.X + Polynomial.C s) : Polynomial K) : PowerSeries K) = 0 at hp
  exact Polynomial.comp_X_add_C_eq_zero_iff.mp (Polynomial.coe_eq_zero_iff.mp hp)

private abbrev shiftToFraction (s : K) : Polynomial K →+* CobleCompletedZFrac K :=
  (cobleCompletionInto K).comp (shiftToSeries K s)

private theorem shiftToFraction_injective (s : K) : Function.Injective (shiftToFraction K s) :=
  (IsFractionRing.injective (PowerSeries K) (CobleCompletedZFrac K)).comp (shiftToSeries_injective K s)

def cobleRatFuncToCompletion (s : K) : RatFunc K →+* CobleCompletedZFrac K :=
  RatFunc.liftRingHom (shiftToFraction K s)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (shiftToFraction K s)
      (shiftToFraction_injective K s))

theorem cobleRatFuncToCompletion_polynomial (s : K) (p : Polynomial K) :
    cobleRatFuncToCompletion K s (algebraMap (Polynomial K) (RatFunc K) p) =
      cobleCompletionInto K (p.eval₂ PowerSeries.C (PowerSeries.C s + PowerSeries.X)) := by
  unfold cobleRatFuncToCompletion
  rw [RatFunc.liftRingHom_algebraMap]
  exact congrArg (cobleCompletionInto K)
    (RingHom.congr_fun (shiftToSeries_eval K s) p)

variable [CharZero K] [IsAlgClosed K]

abbrev originalCobleOppositeCompletedRatMap (i : ActualE0BranchIndex) :=
  cobleRatFuncToCompletion K ((originalCobleEulerAllBranchParameter K i)^2)

theorem original_coble_completed_ratio_p2 (i : ActualE0BranchIndex) :
    originalCobleOppositeCompletedRatMap K i (originalCobleOppositeP2Fraction K) =
      cobleCompletionInto K ((originalCobleOppositeP2 K).eval₂ PowerSeries.C
        (originalCobleOppositeLocalZ K i)) :=
  cobleRatFuncToCompletion_polynomial K _ _

theorem original_coble_completed_ratio_z (i : ActualE0BranchIndex) :
    originalCobleOppositeCompletedRatMap K i (originalCobleOppositeZ K) =
      cobleCompletionInto K (originalCobleOppositeLocalZ K i) :=
  (cobleRatFuncToCompletion_polynomial K _ (Polynomial.X : Polynomial K)).trans
    (congrArg (cobleCompletionInto K) (Polynomial.eval₂_X _ _))

end EPIPaperISexticProj.E0AlgebraicSpecialization
