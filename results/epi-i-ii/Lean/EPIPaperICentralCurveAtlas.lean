import EPIPaperIProjectiveSymbolDegrees
import EPIPaperIWeightChartRestriction

/-! The affine curve chart with its genuine coordinate ring. -/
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
open MvPolynomial hiding X C
variable {d n j m : ℕ}

def Parameter.centralEquiv {A B : Type*} [CommRing A] [CommRing B]
    {t : A} {ρ : A →+* B} (P : Parameter ρ t) (x : A) :
    (A ⧸ baseCurve x t) ≃+* (B ⧸ Ideal.span ({ρ x} : Set B)) := by
  let U := Ideal.span ({ρ x} : Set B)
  let L := Ideal.Quotient.lift (baseCurve x t) ((Ideal.Quotient.mk U).comp ρ)
    (fun _ e => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (P.coeff_mem.mp e)))
  apply RingEquiv.ofBijective L
  constructor
  · apply (injective_iff_map_eq_zero L).mpr
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (P.coeff_mem.mpr
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk U (ρ a) = 0 from h))))
  · intro z
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,rfl⟩ := P.onto b
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩

def planeChart (hx : fibre K x ≠ 0) : WeightChart (Coord (fibre K x)) where
  total := coeffRing K
  fibre := R K
  x := x
  t := tau K
  ρ := fibre K
  param := parameter K
  nonzero := hx
  identify := (parameter K).centralEquiv x

theorem red_plane (hx : fibre K x ≠ 0) (g : coeffRing K) :
    (planeChart hx).red g = res (fibre K x) (fibre K g) := rfl

end
end EPI.Incidence.Coble.TwoWeights
