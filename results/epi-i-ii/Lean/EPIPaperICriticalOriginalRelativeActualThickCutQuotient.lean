import EPIPaperICriticalOriginalRelativeThickModelSeparatorQuotient
import EPIPaperICriticalRelativeReesCoordinateStalkIso

/-! The actual original cut-ring quotient, calibrated in the undelocalized polynomial model.
This is not the compatibility of the two quotient charts or a computation of all global
sections. -/
namespace EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open AlgebraicGeometry MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalRelativeReesCutToModel
open EPIPaperI.CriticalRelativeReesCoordinateStalkIso
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeThickModelSeparatorQuotient
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalActualThickCutIdeal (p : Marks k) (i : Fin 10) (a : Fin 2)
    (n : Fin 10 → ℕ) : Ideal (Cut p i a) :=
  (∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a)

private theorem actualThickCutIdeal_maps_to_same_model_power (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    (originalActualThickCutIdeal p i a n).map (trueCoordinateModel p hp i a).toRingHom =
      ((exceptionalModelIdeal k) ^ n i).map (modelInclusion p i a) := by
  change ((∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a)).map (cutToModel p hp i a) = _
  calc
    _ = Ideal.span ({modelInclusion p i a (X (0 : Fin 2)) ^ n i} : Set (Model p i a)) := by
      rw [original_cut_weighted_product_principal p i a n, Ideal.map_span,
        Set.image_singleton, map_pow, cutToModel_base, modelBase_axis_image, ite_eq_left rfl]
    _ = _ := by
      rw [Ideal.map_pow, exceptionalModelIdeal, Ideal.map_span,
        Set.image_singleton, Ideal.span_singleton_pow]

private def actualThickCutToLocalizedModel (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    (Cut p i a ⧸ originalActualThickCutIdeal p i a n) ≃+*
      (Model p i a ⧸ ((exceptionalModelIdeal k) ^ n i).map (modelInclusion p i a)) :=
  Ideal.quotientEquiv (originalActualThickCutIdeal p i a n) _
    (trueCoordinateModel p hp i a) (actualThickCutIdeal_maps_to_same_model_power p hp i a n).symm

def actualRelativeThickCutToPolynomialQuotient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    (Cut p i a ⧸ originalActualThickCutIdeal p i a n) ≃+*
      Plane k ⧸ (exceptionalModelIdeal k) ^ n i :=
  (actualThickCutToLocalizedModel p hp i a n).trans
    (actualRelativeThickModelWithoutSeparator p hp i a (n i)).symm

private theorem actualThickCutToPolynomialQuotient_mk_readback (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ)
    (z : Cut p i a) (F : Plane k) (h : cutToModel p hp i a z = modelInclusion p i a F) :
    actualRelativeThickCutToPolynomialQuotient p hp i a n
        (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) z) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) F := by
  let A := actualRelativeThickModelWithoutSeparator p hp i a (n i)
  let Q := Ideal.Quotient.mk (((exceptionalModelIdeal k) ^ n i).map (modelInclusion p i a))
  have hz : actualThickCutToLocalizedModel p hp i a n
      (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) z) =
        Q (cutToModel p hp i a z) := rfl
  exact (congrArg A.symm (hz.trans (congrArg Q h))).trans
    (actualRelativeThickModelWithoutSeparator_inv_mk p hp i a (n i) F)

theorem actualRelativeThickCutToPolynomialQuotient_base (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ)
    (F : Plane k) :
    actualRelativeThickCutToPolynomialQuotient p hp i a n
        (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) (cutCoeff p i a F)) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F) :=
  actualThickCutToPolynomialQuotient_mk_readback p hp i a n _ _
    (cutToModel_base p hp i a F)

theorem actualRelativeThickCutToPolynomialQuotient_axis (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    actualRelativeThickCutToPolynomialQuotient p hp i a n
        (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) (cutCoeff p i a (axis p i a))) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (0 : Fin 2)) :=
  actualThickCutToPolynomialQuotient_mk_readback p hp i a n _ _
    ((cutToModel_base p hp i a _).trans
      ((modelBase_axis_image p i a a).trans (congrArg (modelInclusion p i a) (ite_eq_left rfl))))

theorem actualRelativeThickCutToPolynomialQuotient_ratio (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    actualRelativeThickCutToPolynomialQuotient p hp i a n
        (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n)
          (cutMap p i a (ratio p i a (other a)))) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (1 : Fin 2)) :=
  actualThickCutToPolynomialQuotient_mk_readback p hp i a n _ _
    (cutToModel_ratio p hp i a)

end
end EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
