import EPIPaperICriticalActualRelativeTenMarkCenter
import EPIPaperISexticOriginalCoblePlaneRosterInjective
import EPIPaperISexticOriginalCobleReesAffinePuncture

/-! The base of the original Coble §13.3 deformation. Over the actual one-parameter ring, each
ordered affine old mark moves with its prescribed velocity. Its reduced centre is the actual old
Coble affine Rees centre. We do not select the velocity by the normal obstruction map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private def cobleDVRCoordinate (a v : K) : PowerSeries K :=
  PowerSeries.C a + PowerSeries.C v * PowerSeries.X

omit [CharZero K] [IsAlgClosed K] in
private theorem cobleDVRCoordinate_constant (a v : K) :
    PowerSeries.constantCoeff (cobleDVRCoordinate K a v) = a := by
  simp only [cobleDVRCoordinate, map_add, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, add_zero]

omit [CharZero K] [IsAlgClosed K] in
private theorem cobleDVRCoordinate_velocity (a v : K) :
    PowerSeries.coeff 1 (cobleDVRCoordinate K a v) = v := by
  change PowerSeries.coeff 1 (PowerSeries.C a + PowerSeries.C v * PowerSeries.X) = v
  rw [map_add, PowerSeries.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), zero_add]
  have h := PowerSeries.coeff_C_mul_X_pow v 1 1
  exact (congrArg (PowerSeries.coeff (R := K) 1)
    ((congrArg (fun x : PowerSeries K => PowerSeries.C v * x) (pow_one PowerSeries.X)).symm)).trans
      (h.trans (ite_eq_left rfl))

/-- Actual one-DVR arcs, indexed by the already checked original Coble order. -/
def originalCobleDVRMarkedArc (v : Fin 10 → K × K) : Marks K :=
  fun i => (cobleDVRCoordinate K (originalCobleOldRosterA K i) (v i).1,
    cobleDVRCoordinate K (originalCobleOldRosterB K i) (v i).2)

theorem originalCobleDVRMarkedArc_central (v : Fin 10 → K × K) :
    centralMarks (originalCobleDVRMarkedArc K v) =
      fun i => (originalCobleOldRosterA K i, originalCobleOldRosterB K i) := by
  funext i
  exact Prod.ext (cobleDVRCoordinate_constant K _ _) (cobleDVRCoordinate_constant K _ _)

theorem originalCobleDVRMarkedArc_velocity (v : Fin 10 → K × K) (i : Fin 10) :
    (PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).1,
      PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).2) = v i :=
  Prod.ext (cobleDVRCoordinate_velocity K _ _) (cobleDVRCoordinate_velocity K _ _)

theorem originalCobleDVRMarkedArc_central_injective (v : Fin 10 → K × K) :
    Function.Injective (centralMarks (originalCobleDVRMarkedArc K v)) :=
  (congrArg (fun p : Fin 10 → K × K => Function.Injective p)
    (originalCobleDVRMarkedArc_central K v)).mpr (originalCobleFinTenPlaneCoordinate_pair_injective K)

theorem originalCobleDVRMarkedArc_pairwise_coprime (v : Fin 10 → K × K) :
    Pairwise (fun i j => IsCoprime (mark (originalCobleDVRMarkedArc K v) i)
      (mark (originalCobleDVRMarkedArc K v) j)) :=
  marked_pairwise_coprime _ (originalCobleDVRMarkedArc_central_injective K v)

/-- The centre of the affine relative blow-up specializes to the identical
coordinate ideal used by the old strict-transform and normality chain. -/
theorem originalCobleDVRMarkedCenter_specializes (v : Fin 10 → K × K) :
    (center (originalCobleDVRMarkedArc K v)).map
      (MvPolynomial.map (PowerSeries.constantCoeff (R := K))) = OriginalCobleOldCoordinateCenter K := by
  let p := originalCobleDVRMarkedArc K v
  let h := center_specializes p (originalCobleDVRMarkedArc_central_injective K v)
  have hr : EPI.MarkedCenter.center (centralMarks p) = OriginalCobleOldCoordinateCenter K :=
    congrArg (fun q : Fin 10 → K × K => EPI.MarkedCenter.center q)
      (originalCobleDVRMarkedArc_central K v)
  exact h.trans hr

end EPIPaperISexticProj.E0AlgebraicSpecialization
