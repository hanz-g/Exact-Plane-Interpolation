import EPIPaperICobleWLocalCompletedShiftWeight
import EPICobleFormalRootOppositeSign

/-! Typed readback of the two successive polynomial evaluations in the
original completed branch chart.  Keep the two coefficient rings explicit
before comparing their actual opposite coordinates. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open Polynomial
open EPI.CobleOppositeActualFormalSquareRoot
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem completedShiftYMap_at_X (a : K) :
    completedShiftYMap K a (Polynomial.X : K[X]) = completedShiftY K a := by
  rw [completedShiftYMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

omit [CharZero K] in
theorem completedShiftYMap_at_C (a c : K) :
    completedShiftYMap K a (Polynomial.C c) = Polynomial.C (PowerSeries.C c) := by
  rw [completedShiftYMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]

omit [CharZero K] in
theorem completedShiftMap_at_X (a : K) :
    completedShiftMap K a (Polynomial.X : WChartRing K) =
      Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X) := by
  rw [completedShiftMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

omit [CharZero K] in
theorem completedShiftMap_at_C (a : K) (p : K[X]) :
    completedShiftMap K a (Polynomial.C p) = completedShiftYMap K a p := by
  rw [completedShiftMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

end EPIPaperI.CobleWBranchSeries
