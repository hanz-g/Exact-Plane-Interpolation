import EPIPaperICriticalRelativeReesCutToModel

/-! A genuine rational point of the original marked Rees cut. The single
parameter and the same mark survive the evaluation; the selected slope
is a chosen direction on that mark's exceptional fibre. -/
namespace EPIPaperI.CriticalActualRelativeReesDirectionPoint
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut EPIPaperI.CriticalRelativeReesCutToModel
open EPIOneMarkedRees MvPolynomial

noncomputable section
variable {k : Type*} [Field k]

/-- At the direction point U=0 and W reduces to the selected slope. -/
def directionPolyValue (direction : Base k) : Plane k →+* k :=
  eval₂Hom (residue k) (fun d => if d = (0 : Fin 2) then 0 else residue k direction)

private theorem directionPolyValue_C (direction r : Base k) :
    directionPolyValue direction (C r) = residue k r :=
  eval₂Hom_C _ _ r

private theorem directionPolyValue_U (direction : Base k) :
    directionPolyValue direction (X 0) = 0 :=
  (eval₂Hom_X' _ _ (0 : Fin 2)).trans (ite_eq_left rfl)

private theorem directionPolyValue_W (direction : Base k) :
    directionPolyValue direction (X 1) = residue k direction :=
  (eval₂Hom_X' _ _ (1 : Fin 2)).trans (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

theorem directionPolyValue_base (p : Marks k) (i : Fin 10) (a : Fin 2)
    (direction : Base k) :
    (directionPolyValue direction).comp (modelBasePoly p i a) =
      (residue k).comp (MvPolynomial.eval (markCoordinate (p i))) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change directionPolyValue direction (modelBasePoly p i a (C r)) =
      residue k (MvPolynomial.eval (markCoordinate (p i)) (C r))
    rw [modelBasePoly_C, MvPolynomial.eval_C, directionPolyValue_C]
  · intro j
    change directionPolyValue direction (modelBasePoly p i a (X j)) =
      residue k (MvPolynomial.eval (markCoordinate (p i)) (X j))
    rw [MvPolynomial.eval_X]
    have h : directionPolyValue direction (modelBasePoly p i a (axis p i j)) = 0 := by
      rw [modelBasePoly_axis]
      by_cases hj : j = a
      · rw [ite_eq_left hj, directionPolyValue_U]
      · rw [ite_eq_right hj, map_mul, directionPolyValue_U, zero_mul]
    rw [axis, map_sub, modelBasePoly_C, map_sub, directionPolyValue_C, sub_eq_zero] at h
    exact h

def directionModelValue (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) : Model p i a →+* k :=
  IsLocalization.Away.lift (modelSeparator p i a) (g := directionPolyValue direction) (by
    apply isUnit_iff_ne_zero.mpr
    have h := RingHom.congr_fun (directionPolyValue_base p i a direction) (separator p i)
    change directionPolyValue direction (modelSeparator p i a) =
      residue k (MvPolynomial.eval (markCoordinate (p i)) (separator p i)) at h
    rw [h]
    exact separator_residue_at_mark_ne p hp i)

private theorem directionModelValue_read (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (direction : Base k) (f : Plane k) :
    directionModelValue p hp i a direction (modelInclusion p i a f) =
      directionPolyValue direction f :=
  IsLocalization.Away.lift_eq (modelSeparator p i a) _ f

def directionCutValue (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) : Cut p i a →+* k :=
  (directionModelValue p hp i a direction).comp (cutToModel p hp i a)

theorem directionCutValue_base (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) :
    (directionCutValue p hp i a direction).comp (cutCoeff p i a) =
      (residue k).comp (MvPolynomial.eval (markCoordinate (p i))) := by
  apply RingHom.ext
  intro f
  change directionModelValue p hp i a direction (cutToModel p hp i a (cutCoeff p i a f)) =
    residue k (MvPolynomial.eval (markCoordinate (p i)) f)
  rw [cutToModel_base]
  change directionModelValue p hp i a direction (modelInclusion p i a (modelBasePoly p i a f)) =
    residue k (MvPolynomial.eval (markCoordinate (p i)) f)
  rw [directionModelValue_read]
  exact RingHom.congr_fun (directionPolyValue_base p i a direction) f

private theorem directionCutValue_scalar (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (direction r : Base k) :
    directionCutValue p hp i a direction (cutBaseMap p i a r) = residue k r := by
  have h := RingHom.congr_fun (directionCutValue_base p hp i a direction) (C r)
  change directionCutValue p hp i a direction (cutBaseMap p i a r) =
    residue k (MvPolynomial.eval (markCoordinate (p i)) (C r)) at h
  rwa [MvPolynomial.eval_C] at h

/-- Literal residue of t, the actual exceptional generator, and the actual
Rees ratio shifted by this same slope. -/
theorem directionCutValue_coordinates (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (direction : Base k) :
    directionCutValue p hp i a direction (cutBaseMap p i a PowerSeries.X) = 0 ∧
    directionCutValue p hp i a direction (cutCoeff p i a (axis p i a)) = 0 ∧
    directionCutValue p hp i a direction
      (cutMap p i a (ratio p i a (other a)) - cutBaseMap p i a direction) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [directionCutValue_scalar]
    exact PowerSeries.constantCoeff_X
  · have h := RingHom.congr_fun (directionCutValue_base p hp i a direction) (axis p i a)
    change directionCutValue p hp i a direction (cutCoeff p i a (axis p i a)) =
      residue k (MvPolynomial.eval (markCoordinate (p i)) (axis p i a)) at h
    have hEval : MvPolynomial.eval (markCoordinate (p i)) (axis p i a) = 0 := by
      rw [axis, map_sub (MvPolynomial.eval (markCoordinate (p i))),
        MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
    exact h.trans ((congrArg (residue k) hEval).trans (map_zero (residue k)))
  · rw [map_sub, directionCutValue_scalar, sub_eq_zero]
    change directionModelValue p hp i a direction
      (cutToModel p hp i a (cutMap p i a (ratio p i a (other a)))) = residue k direction
    rw [cutToModel_ratio, directionModelValue_read]
    exact directionPolyValue_W direction

def directionCutPoint (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) : PrimeSpectrum (Cut p i a) :=
  PrimeSpectrum.comap (directionCutValue p hp i a direction) (⊥ : PrimeSpectrum k)

theorem directionCutPoint_comap (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) :
    directionCutPoint p hp i a direction =
      PrimeSpectrum.comap (cutToModel p hp i a)
        (PrimeSpectrum.comap (directionModelValue p hp i a direction) (⊥ : PrimeSpectrum k)) :=
  PrimeSpectrum.comap_comp_apply (cutToModel p hp i a) (directionModelValue p hp i a direction) ⊥

end
end EPIPaperI.CriticalActualRelativeReesDirectionPoint
