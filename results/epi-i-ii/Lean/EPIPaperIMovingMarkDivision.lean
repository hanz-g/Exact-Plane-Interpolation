import EPIPaperIHasseExceptionalPower
import EPIPaperIArcSymbolWindows

/-! Division on a moving blow-up chart over the truncated parameter.
The exceptional factors need not be invertible. -/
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


variable {A : Type*} [CommRing A] {t e : A}

def coord (z : PowerSeries K × PowerSeries K) (j : Fin 2) : coeffRing K :=
  MvPolynomial.X j - MvPolynomial.C (markCoordinate z j)

theorem truncated.mapped (h : truncated D b w g) (φ : coeffRing K →+* A)
    (cut : φ (tau K)^(w+1) = 0) (i : Ten)
    (div : ∀ j, e ∣ φ (coord (b i) j)) :
    e^(ordersOf D i) ∣ φ g := by
  obtain ⟨u,rfl,h⟩ := h
  apply marked_power φ (markCoordinate (b i)) div
  intro r hr
  obtain ⟨k,rfl⟩ := slot_exists hr
  have d := map_dvd (φ.comp MvPolynomial.C) (h ⟨i,k⟩)
  rw [map_pow,RingHom.comp_apply,show MvPolynomial.C PowerSeries.X = tau K from rfl,
    cut,zero_dvd_iff] at d
  exact d

theorem truncated.exceptional (h : truncated D b w g) (φ : coeffRing K →+* A)
    (ht : φ (tau K) = t) (i : Ten) (div : ∀ j, e ∣ φ (coord (b i) j)) :
    ∃ f, t^(w+1) ∣ φ g - e^(ordersOf D i) * f := by
  let I : Ideal A := Ideal.span {t^(w+1)}
  let π := Ideal.Quotient.mk I
  have cut : (π.comp φ) (tau K)^(w+1) = 0 := by
    rw [RingHom.comp_apply,ht,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨l,hl⟩ := h.mapped (π.comp φ) cut i (fun j => map_dvd π (div j))
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective l
  refine ⟨f, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_sub,map_mul,map_pow,sub_eq_zero]
  exact hl

end
end EPI.Incidence.Coble.TwoWeights
