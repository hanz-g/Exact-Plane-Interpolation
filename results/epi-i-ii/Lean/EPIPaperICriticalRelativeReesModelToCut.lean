import EPIPaperICriticalActualRelativeReesChart
import Mathlib.Tactic.FinCases

/-! The literal polynomial chart of the same relative ten-marked Rees basic
open. In the model, index 0 is the exceptional coordinate U, index 1 is
the actual direction ratio W, and both coefficients lie in the same k[[t]].
This is the model-to-cut half of the comparison, including uniqueness. -/
namespace EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open MvPolynomial EPIOneMarkedRees

noncomputable section
variable {k : Type*} [Field k]

def other (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem other_ne (a : Fin 2) : other a ≠ a := by
  fin_cases a <;> decide

private theorem eq_axis_or_other (a d : Fin 2) : d = a ∨ d = other a := by
  fin_cases a <;> fin_cases d <;> decide

private def shiftedVariable (a d : Fin 2) : Plane k :=
  if d = a then X 0 else X 0 * X 1

/-- Replace the two actual centered plane coordinates by U and U*W,
without changing any base scalar or the mark. -/
def modelBasePoly (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k →+* Plane k :=
  eval₂Hom C (fun d => shiftedVariable a d + C (markCoordinate (p i) d))

theorem modelBasePoly_C (p : Marks k) (i : Fin 10) (a : Fin 2) (r : Base k) :
    modelBasePoly p i a (C r) = C r :=
  eval₂Hom_C _ _ r

theorem modelBasePoly_axis (p : Marks k) (i : Fin 10) (a d : Fin 2) :
    modelBasePoly p i a (axis p i d) =
      (if d = a then X 0 else X 0 * X 1) := by
  rw [axis, map_sub, modelBasePoly_C]
  change eval₂Hom C (fun j => shiftedVariable a j + C (markCoordinate (p i) j)) (X d) -
      C (markCoordinate (p i) d) = _
  simp only [eval₂Hom_X', add_sub_cancel_right, shiftedVariable]

private theorem modelBasePoly_X (p : Marks k) (i : Fin 10) (a d : Fin 2) :
    modelBasePoly p i a (X d) = shiftedVariable a d + C (markCoordinate (p i) d) :=
  eval₂Hom_X' _ _ d

def modelSeparator (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k :=
  modelBasePoly p i a (separator p i)

abbrev Model (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  Localization.Away (modelSeparator p i a)

abbrev modelInclusion (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k →+* Model p i a :=
  algebraMap (Plane k) (Model p i a)

abbrev modelBase (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k →+* Model p i a :=
  (modelInclusion p i a).comp (modelBasePoly p i a)

private theorem model_zero_readback (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (MvPolynomial.eval (fun _ : Fin 2 => (0 : Base k))).comp (modelBasePoly p i a) =
      MvPolynomial.eval (markCoordinate (p i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.eval _ (modelBasePoly p i a (C r)) = MvPolynomial.eval _ (C r)
    rw [modelBasePoly_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
  · intro d
    change MvPolynomial.eval _ (modelBasePoly p i a (X d)) = MvPolynomial.eval _ (X d)
    rw [modelBasePoly_X, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hz : MvPolynomial.eval (fun _ : Fin 2 => (0 : Base k)) (shiftedVariable a d) = 0 := by
      by_cases h : d = a
      · simp only [shiftedVariable, ite_eq_left h, MvPolynomial.eval_X]
      · simp only [shiftedVariable, ite_eq_right h, map_mul, MvPolynomial.eval_X, zero_mul]
    rw [hz, zero_add]

theorem modelSeparator_ne (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : modelSeparator p i a ≠ 0 := by
  intro h
  have he := RingHom.congr_fun (model_zero_readback p i a) (separator p i)
  change MvPolynomial.eval (fun _ : Fin 2 => (0 : Base k)) (modelSeparator p i a) =
    MvPolynomial.eval (markCoordinate (p i)) (separator p i) at he
  rw [h, map_zero] at he
  apply separator_residue_at_mark_ne p hp i
  rw [← he, map_zero]

/-- Assign to the model variables the actual exceptional coordinate and the
actual homogeneous Rees ratio from the verified chart. -/
def modelPolyToCut (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k →+* Cut p i a :=
  eval₂Hom (cutBaseMap p i a) (fun d =>
    if d = 0 then cutCoeff p i a (axis p i a) else cutMap p i a (ratio p i a (other a)))

theorem modelPolyToCut_C (p : Marks k) (i : Fin 10) (a : Fin 2) (r : Base k) :
    modelPolyToCut p i a (C r) = cutBaseMap p i a r :=
  eval₂Hom_C _ _ r

theorem modelPolyToCut_U (p : Marks k) (i : Fin 10) (a : Fin 2) :
    modelPolyToCut p i a (X 0) = cutCoeff p i a (axis p i a) := by
  exact (eval₂Hom_X' _ _ (0 : Fin 2)).trans (ite_eq_left rfl)

theorem modelPolyToCut_W (p : Marks k) (i : Fin 10) (a : Fin 2) :
    modelPolyToCut p i a (X 1) = cutMap p i a (ratio p i a (other a)) := by
  simp only [modelPolyToCut, eval₂Hom_X', ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]

theorem modelPolyToCut_base (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (modelPolyToCut p i a).comp (modelBasePoly p i a) = cutCoeff p i a := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change modelPolyToCut p i a (modelBasePoly p i a (C r)) = cutBaseMap p i a r
    rw [modelBasePoly_C, modelPolyToCut_C]
  · intro d
    change modelPolyToCut p i a (modelBasePoly p i a (X d)) = cutCoeff p i a (X d)
    rw [modelBasePoly_X, map_add, modelPolyToCut_C]
    have haxis : modelPolyToCut p i a (shiftedVariable a d) = cutCoeff p i a (axis p i d) := by
      rcases eq_axis_or_other a d with h | h
      · subst d
        have hU : shiftedVariable (k := k) a a = X 0 := ite_eq_left rfl
        exact (congrArg (modelPolyToCut p i a) hU).trans (modelPolyToCut_U p i a)
      · subst d
        simp only [shiftedVariable, ite_eq_right (other_ne a), map_mul,
          modelPolyToCut_U, modelPolyToCut_W, ratio_on_cut]
    rw [haxis]
    change cutCoeff p i a (axis p i d) + cutCoeff p i a (C (markCoordinate (p i) d)) =
      cutCoeff p i a (X d)
    rw [← map_add, axis, sub_add_cancel]

private theorem modelPolyToCut_sep (p : Marks k) (i : Fin 10) (a : Fin 2) :
    modelPolyToCut p i a (modelSeparator p i a) =
      cutCoeff p i a (separator p i) :=
  RingHom.congr_fun (modelPolyToCut_base p i a) (separator p i)

/-- Invert exactly the old separator, expressed in the model coordinates. -/
def modelToCut (p : Marks k) (i : Fin 10) (a : Fin 2) : Model p i a →+* Cut p i a :=
  IsLocalization.Away.lift (modelSeparator p i a) (g := modelPolyToCut p i a) (by
    rw [modelPolyToCut_sep]
    exact IsLocalization.Away.algebraMap_isUnit (S := Cut p i a) (coeff p i a (separator p i)))

theorem modelToCut_apply (p : Marks k) (i : Fin 10) (a : Fin 2) (f : Plane k) :
    modelToCut p i a (modelInclusion p i a f) = modelPolyToCut p i a f :=
  IsLocalization.Away.lift_eq (modelSeparator p i a) _ f

theorem modelToCut_base (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (modelToCut p i a).comp (modelBase p i a) = cutCoeff p i a := by
  apply RingHom.ext
  intro f
  change modelToCut p i a (modelInclusion p i a (modelBasePoly p i a f)) = cutCoeff p i a f
  rw [modelToCut_apply]
  exact RingHom.congr_fun (modelPolyToCut_base p i a) f

theorem modelToCut_coordinates (p : Marks k) (i : Fin 10) (a : Fin 2) :
    modelToCut p i a (modelInclusion p i a (X 0)) = cutCoeff p i a (axis p i a) ∧
    modelToCut p i a (modelInclusion p i a (X 1)) = cutMap p i a (ratio p i a (other a)) ∧
    ∀ r : Base k, modelToCut p i a (modelInclusion p i a (C r)) = cutBaseMap p i a r := by
  exact ⟨(modelToCut_apply p i a _).trans (modelPolyToCut_U p i a),
    (modelToCut_apply p i a _).trans (modelPolyToCut_W p i a),
    fun r => (modelToCut_apply p i a _).trans (modelPolyToCut_C p i a r)⟩

/-- The comparison on this actual model localization is uniquely fixed by
the base and the two named coordinates in the actual cut. -/
theorem modelToCut_unique (p : Marks k) (i : Fin 10) (a : Fin 2)
    (f : Model p i a →+* Cut p i a)
    (hu : f (modelInclusion p i a (X 0)) = cutCoeff p i a (axis p i a))
    (hw : f (modelInclusion p i a (X 1)) = cutMap p i a (ratio p i a (other a)))
    (hc : ∀ r : Base k, f (modelInclusion p i a (C r)) = cutBaseMap p i a r) :
    f = modelToCut p i a := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (modelSeparator p i a))
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (hc r).trans ((modelToCut_coordinates p i a).2.2 r).symm
  · intro d
    fin_cases d
    · exact hu.trans (modelToCut_coordinates p i a).1.symm
    · exact hw.trans (modelToCut_coordinates p i a).2.1.symm

end
end EPIPaperI.CriticalRelativeReesModelToCut
