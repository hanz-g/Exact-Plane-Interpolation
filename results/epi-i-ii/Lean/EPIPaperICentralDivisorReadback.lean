import EPIPaperIResidualChartValue

/-! The morphism on the central curve is constructed by reduction.
Linearity is required only after restriction to that curve. -/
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

variable {C : FlagAtlas.{u,v,w} K} {L : C.Total q}

namespace FlagAtlas.Total.Pullback
variable (P : L.Pullback x y (tau K))

def scalars : Prop := ∀ i k,
    (L.X i).red (P.φ i (MvPolynomial.C (PowerSeries.C k))) = algebraMap K (C.A i) k

def ambient (H : P.scalars) (i : C.chart) : R K →ₐ[K] C.A i where
  __ := ((L.X i).red.comp (P.φ i)).comp (MvPolynomial.map PowerSeries.C)
  commutes' k := by
    change (L.X i).red (P.φ i (MvPolynomial.map PowerSeries.C (MvPolynomial.C k))) = _
    rw [MvPolynomial.map_C,H]

theorem reduced (H : P.scalars) (i : C.chart) (F : coeffRing K) :
    P.ambient H i (fibre K F) = (L.X i).red (P.φ i F) := by
  let G := MvPolynomial.map PowerSeries.C (fibre K F)
  have e : fibre K G = fibre K F := by
    unfold G fibre
    rw [MvPolynomial.map_map]
    have h : (constantCoeff : PowerSeries K →+* K).comp PowerSeries.C = RingHom.id _ :=
      RingHom.ext constantCoeff_C
    rw [h,MvPolynomial.map_id]
  change (L.X i).red (P.φ i G) = _
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (map_eq_zero_iff _ (L.X i).identify.injective).mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (L.X i).param.coeff_mem.mpr
  rw [map_sub,P.same_reduction i e,sub_self]
  exact dvd_zero _

def curve (hq : 0 < q) (H : P.scalars) (i : C.chart) : Coord (fibre K x) →ₐ[K] C.A i :=
  Ideal.Quotient.liftₐ (ideal (fibre K x)) (P.ambient H i) (by
    intro r h
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,P.reduced]
    suffices (L.X i).red (P.φ i x) = 0 by rw [this,zero_mul]
    apply (map_eq_zero_iff _ (L.X i).identify.injective).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (L.X i).param.coeff_mem.mpr
    rw [P.eq,map_add,map_mul,map_mul,map_pow,(L.X i).param.vanish,
        zero_pow hq.ne',zero_mul,add_zero]
    exact dvd_mul_left _ _)

theorem curve_read (hq : 0 < q) (H : P.scalars) (i : C.chart) (F : coeffRing K) :
    P.curve hq H i (res (fibre K x) (fibre K F)) = (L.X i).red (P.φ i F) :=
  P.reduced H i F

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
