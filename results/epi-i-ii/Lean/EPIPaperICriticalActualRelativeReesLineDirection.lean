import EPIPaperICriticalActualRelativeReesChart
import Mathlib.Tactic.Ring

/-! Literal pullback of the line through the chosen labelled point on its
actual Rees chart. This computes the local line factor at the seam-free E₁
direction of Prop 2.1, provided the original line and point are supplied.
It does not identify the global deformed Cartier divisors. -/
namespace EPIPaperI.CriticalActualRelativeReesLineDirection
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart

noncomputable section
variable {k : Type*} [Field k]

def markedLine (p : Marks k) (i : Fin 10) (a b : Fin 2)
    (lineU lineV : Base k) : Plane k :=
  MvPolynomial.C lineU * axis p i a + MvPolynomial.C lineV * axis p i b

def chartLineFactor (p : Marks k) (i : Fin 10) (a b : Fin 2)
    (lineU lineV : Base k) : Cut p i a :=
  cutBaseMap p i a lineU + cutBaseMap p i a lineV * cutMap p i a (ratio p i a b)

theorem original_line_pullback_factor (p : Marks k) (i : Fin 10) (a b : Fin 2)
    (lineU lineV : Base k) :
    cutCoeff p i a (markedLine p i a b lineU lineV) =
      cutCoeff p i a (axis p i a) * chartLineFactor p i a b lineU lineV := by
  unfold markedLine chartLineFactor
  rw [map_add, map_mul, map_mul, ← ratio_on_cut p i a b]
  change cutBaseMap p i a lineU * cutCoeff p i a (axis p i a) +
    cutBaseMap p i a lineV * (cutCoeff p i a (axis p i a) * cutMap p i a (ratio p i a b)) =
      cutCoeff p i a (axis p i a) *
        (cutBaseMap p i a lineU + cutBaseMap p i a lineV * cutMap p i a (ratio p i a b))
  ring

/-- Center the chart ratio at the exact specified direction of the same line. -/
theorem original_line_factor_at_direction (p : Marks k) (i : Fin 10) (a b : Fin 2)
    (lineU lineV direction : Base k) (h : lineU + lineV * direction = 0) :
    chartLineFactor p i a b lineU lineV =
      cutBaseMap p i a lineV * (cutMap p i a (ratio p i a b) - cutBaseMap p i a direction) := by
  have he : lineU = -(lineV * direction) := eq_neg_of_add_eq_zero_left h
  unfold chartLineFactor
  rw [he, map_neg, map_mul]
  ring

end
end EPIPaperI.CriticalActualRelativeReesLineDirection
