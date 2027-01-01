import EPIPaperICriticalActualRelativeReesChart
import EPIPaperICriticalMarkedPolynomialForwardLift
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Forward divisibility in the actual marked Rees cut reduced modulo the
square of the one original DVR parameter. No replacement chart, no claim
of a global dual-number section is made here. -/
namespace EPIPaperI.CriticalActualMarkedCutSecondOrder

open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open MvPolynomial EPIOneMarkedRees

noncomputable section

variable {k : Type*} [Field k]

abbrev baseSecondIdeal (k : Type*) [Field k] : Ideal (Base k) :=
  Ideal.span {(parameter k) ^ 2}

abbrev cutSecondIdeal (p : Marks k) (i : Fin 10) (a : Fin 2) : Ideal (Cut p i a) :=
  Ideal.span {(cutBaseMap p i a (parameter k)) ^ 2}

abbrev BaseSecond (k : Type*) [Field k] := Base k ⧸ baseSecondIdeal k

abbrev CutSecond (p : Marks k) (i : Fin 10) (a : Fin 2) := Cut p i a ⧸ cutSecondIdeal p i a

def baseToCutSecond (p : Marks k) (i : Fin 10) (a : Fin 2) : BaseSecond k →+* CutSecond p i a :=
  Ideal.Quotient.lift (baseSecondIdeal k)
    ((Ideal.Quotient.mk (cutSecondIdeal p i a)).comp (cutBaseMap p i a))
    (fun r hr => by
      change Ideal.Quotient.mk (cutSecondIdeal p i a) (cutBaseMap p i a r) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hm := Ideal.mem_map_of_mem (cutBaseMap p i a) hr
      change cutBaseMap p i a r ∈ (Ideal.span {(parameter k) ^ 2}).map (cutBaseMap p i a) at hm
      rwa [Ideal.map_span, Set.image_singleton, map_pow] at hm)

theorem actual_cut_square_uniformizer_zero (p : Marks k) (i : Fin 10) (a : Fin 2) :
    ((Ideal.Quotient.mk (cutSecondIdeal p i a)) (cutBaseMap p i a (parameter k))) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem actual_cut_second_order_forward_principal_power
    (p : Marks k) (i : Fin 10) (a : Fin 2) (m : ℕ) (F : Plane k)
    (hzero : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < m →
      ((MvPolynomial.map (Ideal.Quotient.mk (baseSecondIdeal k)))
        (shiftToMarkedOrigin (markCoordinate (p i)) F)).coeff d = 0) :
    let mk := Ideal.Quotient.mk (cutSecondIdeal p i a)
    mk (cutCoeff p i a F) ∈ (Ideal.span {mk (cutCoeff p i a (axis p i a))}) ^ m := by
  intro mk
  let f := mk.comp (cutCoeff p i a)
  let u := mk (cutCoeff p i a (axis p i a))
  have hscalar :
      f.comp (MvPolynomial.C : Base k →+* Plane k) =
        (baseToCutSecond p i a).comp (Ideal.Quotient.mk (baseSecondIdeal k)) := by
    apply RingHom.ext
    intro r
    change mk (cutBaseMap p i a r) =
      baseToCutSecond p i a (Ideal.Quotient.mk (baseSecondIdeal k) r)
    rfl
  have haxes (j : Fin 2) :
      f (X j - C (markCoordinate (p i) j)) ∈ Ideal.span ({u} : Set (CutSecond p i a)) := by
    change mk (cutCoeff p i a (axis p i j)) ∈ Ideal.span {u}
    have hratio : u * mk (cutMap p i a (ratio p i a j)) =
        mk (cutCoeff p i a (axis p i j)) := by
      change mk (cutCoeff p i a (axis p i a)) * mk (cutMap p i a (ratio p i a j)) =
        mk (cutCoeff p i a (axis p i j))
      rw [← map_mul, ratio_on_cut]
    rw [← hratio]
    exact (Ideal.span ({u} : Set (CutSecond p i a))).mul_mem_right _ (Ideal.mem_span_singleton_self _)
  exact marked_polynomial_forward_from_shifted_coefficients
    (Ideal.Quotient.mk (baseSecondIdeal k)) (baseToCutSecond p i a) f hscalar
    (markCoordinate (p i)) u m F haxes hzero

end
end EPIPaperI.CriticalActualMarkedCutSecondOrder
