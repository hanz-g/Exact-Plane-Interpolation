import EPIPaperICriticalRelativeReesModelToCut
import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! The genuine converse direction, using the existing universal property of
the affine blowup of the full marked centre. The model contains U and W,
and never inverts U or the original base parameter. -/
namespace EPIPaperI.CriticalRelativeReesCutToModel
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut MvPolynomial HomogeneousLocalization

noncomputable section
variable {k : Type*} [Field k]

theorem modelBase_axis_image (p : Marks k) (i : Fin 10) (a d : Fin 2) :
    modelBase p i a (axis p i d) =
      modelInclusion p i a (if d = a then X 0 else X 0 * X 1) := by
  change modelInclusion p i a (modelBasePoly p i a (axis p i d)) = _
  rw [modelBasePoly_axis]

theorem modelBase_sep_unit (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsUnit (modelBase p i a (separator p i)) := by
  change IsUnit (algebraMap (Plane k) (Model p i a) (modelSeparator p i a))
  exact IsLocalization.Away.algebraMap_isUnit (modelSeparator p i a)

theorem modelDenominator (p : Marks k) (i : Fin 10) (a : Fin 2) :
    modelBase p i a (denominator p i a) =
      modelBase p i a (separator p i) * modelInclusion p i a (X 0) := by
  rw [denominator, map_mul, modelBase_axis_image, ite_eq_left rfl]

theorem span_modelDenominator (p : Marks k) (i : Fin 10) (a : Fin 2) :
    Ideal.span {modelBase p i a (denominator p i a)} =
      Ideal.span {modelInclusion p i a (X 0)} := by
  rw [modelDenominator, Ideal.span_singleton_mul_left_unit (modelBase_sep_unit p i a)]

/-- The full marked ideal becomes principal, after inverting only the
chosen evaluated separator of the very same roster. -/
theorem modelPrincipal (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) :
    (center p).map (modelBase p i a) ≤ Ideal.span {modelBase p i a (denominator p i a)} := by
  rw [span_modelDenominator,
    center_map_on_separator p hp i (modelBase p i a) (modelBase_sep_unit p i a),
    mark, Ideal.map_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
  rw [modelBase_axis_image]
  by_cases hd : d = a
  · rw [ite_eq_left hd]
    exact Ideal.mem_span_singleton_self _
  · rw [ite_eq_right hd, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem modelU_ne (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : modelInclusion p i a (X 0) ≠ 0 := by
  have hinj : Function.Injective (modelInclusion p i a) :=
    IsLocalization.injective (Model p i a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (modelSeparator_ne p hp i a))
  intro hz
  exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (hz.trans (map_zero (modelInclusion p i a)).symm))

theorem modelDenominator_regular (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : IsLeftRegular (modelBase p i a (denominator p i a)) := by
  let : IsDomain (Model p i a) := Localization.Away.isDomain (modelSeparator_ne p hp i a)
  have hn : modelBase p i a (denominator p i a) ≠ 0 := by
    rw [modelDenominator]
    exact mul_ne_zero (modelBase_sep_unit p i a).ne_zero (modelU_ne p hp i a)
  exact fun _ _ h => mul_left_cancel₀ hn h

abbrev SourceDenomAway (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  Localization.Away (denominator p i a)

abbrev FractionChart (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  (center p).affineBlowup (denominator p i a) (SourceDenomAway p i a)

def nativeToFractionChart (p : Marks k) (i : Fin 10) (a : Fin 2) :
    Chart p i a ≃+* FractionChart p i a :=
  (reesAlgebra.awayEquivAffineBlowup (SourceDenomAway p i a)
    (denominator_mem_center p i a)).toRingEquiv

theorem nativeToFractionChart_coeff (p : Marks k) (i : Fin 10) (a : Fin 2) (f : Plane k) :
    nativeToFractionChart p i a (coeff p i a f) = algebraMap (Plane k) (FractionChart p i a) f := by
  let : Algebra (Plane k) (Chart p i a) :=
    HomogeneousLocalization.algebra (reesAlgebra.grade (center p)) (Submonoid.powers (degreeOne p i a))
  let e : Chart p i a ≃ₐ[Plane k] FractionChart p i a :=
    reesAlgebra.awayEquivAffineBlowup (SourceDenomAway p i a) (denominator_mem_center p i a)
  change e (algebraMap (Plane k) (Chart p i a) f) = algebraMap (Plane k) (FractionChart p i a) f
  exact AlgEquiv.commutes (R := Plane k) (A₁ := Chart p i a) (A₂ := FractionChart p i a) e f

/-- Here the model is an algebra for the original base through substitution,
not through the underlying polynomial localization coefficient instance. -/
def fractionToModel (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) :
    letI : Algebra (Plane k) (Model p i a) := (modelBase p i a).toAlgebra
    FractionChart p i a →ₐ[Plane k] Model p i a := by
  letI : Algebra (Plane k) (Model p i a) := (modelBase p i a).toAlgebra
  exact Ideal.affineBlowupLift (center p) (denominator p i a) (SourceDenomAway p i a)
    (modelPrincipal p hp i a) (modelDenominator_regular p hp i a)

/-- Forget precisely the substituted-base algebra, not the ambient Ore
localization's unrelated coefficient algebra. -/
private def fractionToModelRingHom (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : FractionChart p i a →+* Model p i a := by
  letI : Algebra (Plane k) (Model p i a) := (modelBase p i a).toAlgebra
  let g : FractionChart p i a →ₐ[Plane k] Model p i a := fractionToModel p hp i a
  exact g.toRingHom

private theorem fractionToModelRingHom_coeff (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (f : Plane k) :
    fractionToModelRingHom p hp i a (algebraMap (Plane k) (FractionChart p i a) f) =
      modelBase p i a f := by
  let : Algebra (Plane k) (Model p i a) := (modelBase p i a).toAlgebra
  let g : FractionChart p i a →ₐ[Plane k] Model p i a := fractionToModel p hp i a
  change g (algebraMap (Plane k) (FractionChart p i a) f) = modelBase p i a f
  exact g.commutes f

def nativeToModel (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : Chart p i a →+* Model p i a :=
  (fractionToModelRingHom p hp i a).comp (nativeToFractionChart p i a).toRingHom

theorem nativeToModel_coeff (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (f : Plane k) :
    nativeToModel p hp i a (coeff p i a f) = modelBase p i a f := by
  change fractionToModelRingHom p hp i a (nativeToFractionChart p i a (coeff p i a f)) =
    modelBase p i a f
  exact (congrArg (fractionToModelRingHom p hp i a) (nativeToFractionChart_coeff p i a f)).trans
    (fractionToModelRingHom_coeff p hp i a f)

def cutToModel (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : Cut p i a →+* Model p i a :=
  IsLocalization.Away.lift (coeff p i a (separator p i))
    (g := nativeToModel p hp i a) (by rw [nativeToModel_coeff]; exact modelBase_sep_unit p i a)

theorem cutToModel_native (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (z : Chart p i a) :
    cutToModel p hp i a (cutMap p i a z) = nativeToModel p hp i a z :=
  IsLocalization.Away.lift_eq (coeff p i a (separator p i)) _ z

theorem cutToModel_base (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (f : Plane k) :
    cutToModel p hp i a (cutCoeff p i a f) = modelBase p i a f :=
  (cutToModel_native p hp i a _).trans (nativeToModel_coeff p hp i a f)

theorem cutToModel_ratio (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) :
    cutToModel p hp i a (cutMap p i a (ratio p i a (other a))) =
      modelInclusion p i a (X 1) := by
  let : IsDomain (Model p i a) := Localization.Away.isDomain (modelSeparator_ne p hp i a)
  have h := congrArg (cutToModel p hp i a) (ratio_on_cut p i a (other a))
  rw [map_mul, cutToModel_base, cutToModel_base, modelBase_axis_image,
    modelBase_axis_image, ite_eq_left rfl, ite_eq_right (other_ne a), map_mul] at h
  exact mul_left_cancel₀ (modelU_ne p hp i a) h

end
end EPIPaperI.CriticalRelativeReesCutToModel
