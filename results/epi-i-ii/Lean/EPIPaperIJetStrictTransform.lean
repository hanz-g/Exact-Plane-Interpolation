import EPIPaperIMovingBlowupCoordinates
import EPIPaperIContactRankTests

/-! An actual quotient on the two ordinary blowup charts modulo a
power of the parameter, compatible with reduction to the strict
transform on the central fibre. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


open PlaneBlowup Cusp
attribute [local instance 2100] Field.toCommRing
variable {z : PowerSeries K × PowerSeries K} {l : Ten} {i : Fin 2}

theorem moving_tau (z : PowerSeries K × PowerSeries K) (i : Fin 2) :
    moving z i (tau K) = tau K := moving_C ..

theorem moving_axis (z : PowerSeries K × PowerSeries K) (i j : Fin 2) :
    moving z i (coord z j) =
      MvPolynomial.X 0 * PlaneBlowup.ray i (MvPolynomial.X 1) j := by
  rw [coord,map_sub,moving_X,moving_C,add_sub_cancel_right]

theorem truncated.strict_chart (h : truncated D b w g) (l : Ten) (i : Fin 2) :
    tau K ^ (w+1) ∣ moving (b l) i g - MvPolynomial.X 0 ^ ordersOf D l *
      strict (b l) i (ordersOf D l) g := by
  have low : ∀ e : Fin 2 →₀ ℕ, e.degree < ordersOf D l →
      (PowerSeries.X : PowerSeries K)^(w+1) ∣
        (atPoint (markCoordinate (b l)) g).coeff e := by
    obtain ⟨u,rfl,t⟩ := h
    intro e hlt
    obtain ⟨k,rfl⟩ := slot_exists hlt
    exact t ⟨l,k⟩
  have u := polar_error i (atPoint (markCoordinate (b l)) g) low
  rw [map_pow] at u
  exact u

theorem reduced_strict (u : reduceMarks constantCoeff b = v) (l : Ten)
    (i : Fin 2) (m : ℕ) (g : coeffRing K) :
    fibre K (strict (b l) i m g) = strict (v l) i m (fibre K g) := by
  subst v
  unfold fibre reduceMarks
  rw [PlaneBlowup.strict_map]

theorem truncated.chart_form (h : truncated D b w g) (l : Ten) (i : Fin 2) :
    ∃ e, moving (b l) i g = MvPolynomial.X 0 ^ ordersOf D l *
      strict (b l) i (ordersOf D l) g + tau K^(w+1)*e := by
  obtain ⟨e,eq⟩ := h.strict_chart l i
  exact ⟨e,sub_eq_iff_eq_add'.mp eq⟩

end
end EPI.Incidence.Coble.TwoWeights
