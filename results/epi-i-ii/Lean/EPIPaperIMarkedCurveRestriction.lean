import EPIPaperIMarkedChartEquations

/-! Restriction to the strict transform on the central fibre. This
is a morphism from the actual polynomial quotient of the plane curve.
The error of the moving equation supplies the affine transition term. -/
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

namespace MarkedCharts
variable (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2)

def blowAlg (p : K × K) (i : Fin 2) : R K →ₐ[K] R K where
  toRingHom := blow p i
  commutes' := blow_C p i

abbrev localEq (b : Ten → PowerSeries K × PowerSeries K) (A : Div) (x : coeffRing K)
    (l : Ten) (i : Fin 2) :=
  strict (b l) i (ordersOf A l) x

def traceAt (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2) :
    Coord (fibre K x) →ₐ[K] Coord (fibre K (localEq b A x l i)) :=
  Ideal.Quotient.liftₐ _ ((res _).comp (blowAlg (v l) i)) (by
    intro r h
    change res _ (blow (v l) i r) = 0
    rw [res_zero,localEq,reduced_strict M.central]
    have e := map_dvd (blow (v l) i) (Ideal.mem_span_singleton.mp h)
    rw [strict_factor i (M.curve.order l).1] at e
    exact dvd_trans (dvd_mul_left _ _) e)

theorem trace_eval (g : coeffRing K) :
    M.traceAt l i (res (fibre K x) (fibre K g)) =
      res (fibre K (localEq b A x l i)) (fibre K (moving (b l) i g)) := by
  rw [fibre_moving M.central]
  rfl

variable [Infinite K]

def overAt (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2) :
    (planeChart M.curve.nz).Over (planeChart (M.nonzero l i)) (M.traceAt l i).toRingHom q where
  φ := moving (b l) i
  base := moving_tau ..
  u := MvPolynomial.X 0 ^ ordersOf A l
  z := M.error l i
  eq := M.equation l i
  residue := fun g => (M.trace_eval l i g).symm

end MarkedCharts

end
end EPI.Incidence.Coble.TwoWeights
