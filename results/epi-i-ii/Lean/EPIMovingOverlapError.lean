import EPIPolarOverlap

/-! The chart remainders agree up to translation in the normal
coordinate. Extract one time coefficient after evaluating the
chart in an arbitrary ring, including an exceptional thickening. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {A : Type v} [CommRing A] {B : Type w} [CommRing B]

open PlaneBlowup

namespace ChartOverlap
variable (φ : Bin K →+* B)

def throughTime : coeffRing K →+* PowerSeries B :=
  eval₂Hom (PowerSeries.map (φ.comp C)) (fun i => PowerSeries.C (φ (X i)))

theorem through_C (x : PowerSeries K) :
    throughTime φ (C x) = PowerSeries.map (φ.comp C) x := eval₂Hom_C ..

theorem through_X (i : Fin 2) : throughTime φ (X i) = PowerSeries.C (φ (X i)) :=
  eval₂Hom_X' ..

theorem through_zero (g : coeffRing K) :
    PowerSeries.coeff 0 (throughTime φ g) = φ (fibre K g) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [through_C,fibre,map_C,← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]
    rfl
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf,through_X,PowerSeries.constantCoeff_C,fibre,map_X]

variable {φ ψ : Bin K →+* B}

theorem through_overlap (h : ChartOverlap φ ψ) :
    ChartOverlap (throughTime φ) (throughTime ψ) := by
  have he : φ.comp C = ψ.comp C := RingHom.ext h.same
  constructor
  · intro e
    rw [through_C,through_C,he]
  · rw [through_X,through_X,through_X,h.radius,map_mul]
  · rw [through_X,through_X,← map_mul,h.inverse,map_one]

variable {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K} {D : Div}
  {x : coeffRing K} {q : ℕ}

theorem time_coefficient (M : MarkedCharts v b D x q) (l : Ten) (i : Fin 2) :
    PowerSeries.coeff q (throughTime φ (moving (b l) i x)) =
      φ (X 0)^ordersOf D l * PowerSeries.coeff q (throughTime φ (MarkedCharts.localEq b D x l i)) +
        φ (fibre K (M.error l i)) := by
  rw [M.equation,map_add,map_mul,map_mul,map_pow,map_pow,through_X,← map_pow,
    tau,through_C,PowerSeries.map_X,map_add,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',ite_eq_left (le_refl q),Nat.sub_self,through_zero]

theorem error_difference (h : ChartOverlap φ ψ) (M : MarkedCharts v b D x q) (l : Ten) :
    ψ (X 0)^ordersOf D l ∣ ψ (fibre K (M.error l 1)) - φ (fibre K (M.error l 0)) := by
  have e := congrArg (PowerSeries.coeff q) (h.through_overlap.same_moving (b l) x)
  rw [time_coefficient M,time_coefficient M,h.radius,mul_pow] at e
  refine ⟨ψ (X 1)^ordersOf D l *
    PowerSeries.coeff q (throughTime φ (MarkedCharts.localEq b D x l 0)) -
    PowerSeries.coeff q (throughTime ψ (MarkedCharts.localEq b D x l 1)),?_⟩
  linear_combination -e

end ChartOverlap
end
end EPI.Incidence.Coble.TwoWeights
