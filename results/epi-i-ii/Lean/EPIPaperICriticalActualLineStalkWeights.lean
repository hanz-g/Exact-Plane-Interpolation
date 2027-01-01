import EPIPaperICriticalActualRelativeReesLineDirection
import EPIPaperIActualInitialWeightIdeals

/-! The original strict line factor at its direction and the original
exceptional coordinate, localized at an actual point of the same Rees
cut. Normalizing the line by its true unit does not replace any marked
ideal, the section, or the base parameter. -/
namespace EPIPaperI.CriticalActualLineStalkWeights
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesLineDirection EPIPaperI.ActualInitialWeightIdeals

noncomputable section
variable {k : Type*} [Field k]

abbrev LineStalk {p : Marks k} {i : Fin 10} {a : Fin 2} (y : PrimeSpectrum (Cut p i a)) :=
  Localization.AtPrime y.asIdeal

abbrev localCutMap {p : Marks k} {i : Fin 10} {a : Fin 2}
    (y : PrimeSpectrum (Cut p i a)) : Cut p i a →+* LineStalk y :=
  algebraMap (Cut p i a) (LineStalk y)

abbrev localBase (p : Marks k) (i : Fin 10) (a : Fin 2)
    (y : PrimeSpectrum (Cut p i a)) : Base k →+* LineStalk y :=
  (localCutMap y).comp (cutBaseMap p i a)

abbrev localT (p : Marks k) (i : Fin 10) (a : Fin 2)
    (y : PrimeSpectrum (Cut p i a)) : LineStalk y :=
  localBase p i a y PowerSeries.X

abbrev localAxis (p : Marks k) (i : Fin 10) (a : Fin 2)
    (y : PrimeSpectrum (Cut p i a)) : LineStalk y :=
  localCutMap y (cutCoeff p i a (axis p i a))

abbrev localLine (p : Marks k) (i : Fin 10) (a b : Fin 2)
    (y : PrimeSpectrum (Cut p i a)) (lineU lineV : Base k) : LineStalk y :=
  localCutMap y (chartLineFactor p i a b lineU lineV)

abbrev localCenteredRatio (p : Marks k) (i : Fin 10) (a b : Fin 2)
    (y : PrimeSpectrum (Cut p i a)) (direction : Base k) : LineStalk y :=
  localCutMap y (cutMap p i a (ratio p i a b) - cutBaseMap p i a direction)

/-- The original line factor in the true local ring, not a selected
polynomial before pulling back the Rees projection. -/
theorem line_factor_in_actual_stalk
    (p : Marks k) (i : Fin 10) (a b : Fin 2) (y : PrimeSpectrum (Cut p i a))
    (lineU lineV direction : Base k) (h : lineU + lineV * direction = 0) :
    localLine p i a b y lineU lineV =
      localBase p i a y lineV * localCenteredRatio p i a b y direction := by
  change localCutMap y (chartLineFactor p i a b lineU lineV) =
    localCutMap y (cutBaseMap p i a lineV) *
      localCutMap y (cutMap p i a (ratio p i a b) - cutBaseMap p i a direction)
  rw [original_line_factor_at_direction p i a b lineU lineV direction h, map_mul]

/-- In the same actual stalk, dividing the fast equation by the unit from
this actual line does not change its weighted ideal, for every weight. -/
theorem fast_weight_ideal_in_actual_line_stalk
    (p : Marks k) (i : Fin 10) (a b : Fin 2) (y : PrimeSpectrum (Cut p i a))
    (lineU lineV direction : Base k) (h : lineU + lineV * direction = 0)
    (hV : residue k lineV ≠ 0) (q wf : ℕ) :
    initialWeightIdeal (localLine p i a b y lineU lineV) (localT p i a y) q wf =
      initialWeightIdeal (localCenteredRatio p i a b y direction) (localT p i a y) q wf := by
  have hVunit : IsUnit lineV := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hV)
  obtain ⟨u, hu⟩ := hVunit.map (localBase p i a y)
  have hchange : localLine p i a b y lineU lineV =
      (u : LineStalk y) * localCenteredRatio p i a b y direction + (localT p i a y) ^ q * 0 := by
    rw [hu, mul_zero, add_zero]
    exact line_factor_in_actual_stalk p i a b y lineU lineV direction h
  exact initialWeightIdeal_eq_of_unit_coordinate_change u q wf hchange

end
end EPIPaperI.CriticalActualLineStalkWeights
