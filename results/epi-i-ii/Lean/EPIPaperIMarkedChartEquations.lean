import EPIPaperIFiniteSymbolDegrees
import EPIPaperIExceptionalRegular
import EPIPaperIWeightChartCongruence

/-! The parameter jets of the moving curve determine equations
on both charts at each of the ten points. -/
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


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

theorem truncated.degree (h : truncated D b w g) : g.totalDegree ≤ D.1.toNat := by
  obtain ⟨z,rfl,_⟩ := h
  exact Smoothing.unpack_le z

structure MarkedCharts (v : Ten → K × K) (b : Ten → PowerSeries K × PowerSeries K)
    (A : Div) (x : coeffRing K) (q : ℕ) where
  central : reduceMarks constantCoeff b = v
  curve : Actual v A (fibre K x)
  degree : x.totalDegree ≤ (fibre K x).totalDegree
  error : Ten → Fin 2 → coeffRing K
  equation : ∀ l i, moving (b l) i x = MvPolynomial.X 0 ^ ordersOf A l *
    strict (b l) i (ordersOf A l) x + tau K^q * error l i

theorem markedCharts_exists (hq : 0 < q) (h : reduceMarks constantCoeff b = v)
    (hx : Actual v A (fibre K x)) (e : truncated A b (q-1) x) :
    Nonempty (MarkedCharts v b A x q) := by
  choose z hz using e.chart_form
  rw [Nat.sub_add_cancel hq] at hz
  refine ⟨⟨h,hx,?_,z,hz⟩⟩
  have d := e.degree
  rw [← hx.degree,Int.toNat_natCast] at d
  exact d

theorem fibre_moving (h : reduceMarks constantCoeff b = v) (l : Ten) (i : Fin 2) (g : coeffRing K) :
    fibre K (moving (b l) i g) = blow (v l) i (fibre K g) := by
  subst v
  have e : (fibre K).comp (moving (b l) i) =
      (blow (reduceMarks constantCoeff b l) i).comp (fibre K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, moving_C, fibre, MvPolynomial.map_C, blow_C]
    · intro j
      simp only [RingHom.comp_apply, moving_X, fibre, map_add, map_mul,
        MvPolynomial.map_C,MvPolynomial.map_X,blow_X,coords_map,reduceMarks]
      simp [PlaneBlowup.ray,apply_ite]
  exact DFunLike.congr_fun e g

theorem MarkedCharts.nonzero [Infinite K] (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2) :
    fibre K (strict (b l) i (ordersOf A l) x) ≠ 0 := by
  rw [reduced_strict M.central]
  intro e
  exact strict_misses_axis (M.curve.order l) i (e ▸ dvd_zero _)

end
end EPI.Incidence.Coble.TwoWeights
