import EPIPaperIJetCorrection
import EPIPaperIIncidenceOnArc

/-! Read the moving equation on the exceptional charts directly from
one column of the jet obstruction. The leading row may be zero. -/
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

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

variable {z : CoeffCol A → PowerSeries K}

theorem leading_row (z : CoeffCol A → PowerSeries K)
    (h : ∀ j, (PowerSeries.X : PowerSeries K)^q ∣ jetRows A b z j)
    (M : MarkedCharts v b A (Seam.unpack z) q) (l : Ten) (i : Fin 2) :
    fibre K (M.error l i) = jetCorrection i (ordersOf A l)
      (fun j => PowerSeries.coeff q (jetRows A b z ⟨l,j⟩)) := by
  choose u hu using h
  have s : pack (ordersOf A l) (atPoint (markCoordinate (b l)) (Seam.unpack z)) =
      fun j => (PowerSeries.X : PowerSeries K)^q * u ⟨l,j⟩ :=
    funext fun j => hu ⟨l,j⟩
  have r := correction_calc i (ordersOf A l) (atPoint (markCoordinate (b l)) (Seam.unpack z))
  rw [s,correction_scale,map_pow] at r
  have eq := M.equation l i
  have ne : tau K ≠ 0 := MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero
  have co : M.error l i = jetCorrection i (ordersOf A l) (fun j => u ⟨l,j⟩) :=
    mul_left_cancel₀ (pow_ne_zero q ne) ((sub_eq_iff_eq_add'.mpr eq).symm.trans r)
  rw [co,fibre,correction_map]
  apply congrArg
  funext j
  rw [Function.comp_apply,hu]
  simpa only [zero_add,PowerSeries.coeff_zero_eq_constantCoeff] using
    (PowerSeries.coeff_X_pow_mul (u ⟨l,j⟩) q 0).symm

end
end EPI.Incidence.Coble.TwoWeights
