import EPIPaperIExtendingSections
import EPIPaperITwoSymbolSaturation
import EPI.CobleStep

/-! The chart containing the generic points of both curves, in the
actual Hasse model of the ten marked sections. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}

abbrev coeffRing (K : Type*) [Field K] := MvPolynomial (Fin 2) (PowerSeries K)
abbrev tau (K : Type*) [Field K] : coeffRing K := MvPolynomial.C PowerSeries.X
abbrev fibre (K : Type*) [Field K] : coeffRing K →+* R K := MvPolynomial.map constantCoeff

theorem parameter (K : Type*) [Field K] : Parameter (fibre K) (tau K) := by
  refine ⟨MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero,?_,?_,?_⟩
  · simp [fibre,tau]
  · intro z hz
    rw [MvPolynomial.as_sum z]
    apply Finset.dvd_sum
    intro d _
    have hd : constantCoeff (z.coeff d) = 0 := by
      rw [← MvPolynomial.coeff_map]
      change (fibre K z).coeff d = 0
      rw [hz]
      simp
    obtain ⟨r,e⟩ := PowerSeries.X_dvd_iff.mpr hd
    exact ⟨MvPolynomial.monomial d r,by rw [e,tau,MvPolynomial.C_mul_monomial]⟩
  · exact MvPolynomial.map_surjective _ (fun a => ⟨PowerSeries.C a,constantCoeff_C _⟩)

abbrev Lifts (D : Div) (b : Ten → PowerSeries K × PowerSeries K) :=
  LinearMap.ker (jetRows D b)

def value (z : Lifts D b) : coeffRing K := Seam.unpack z.val

theorem value_step (z : Lifts D b) :
    value ((PowerSeries.X : PowerSeries K) • z) = tau K * value z := by
  change Seam.unpack (PowerSeries.X • z.val) = tau K * Seam.unpack z.val
  simp only [Seam.unpack,Pi.smul_apply,tau,Finset.mul_sum,MvPolynomial.C_mul_monomial,smul_eq_mul]

theorem extends_iff (g : R K) :
    g ∈ extending D b ↔ ∃ z : Lifts D b, fibre K (value z) = g := by
  rw [extending_iff]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨⟨z,LinearMap.mem_ker.mpr h⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,LinearMap.mem_ker.mp z.property,rfl⟩

theorem central (z : Lifts D b) :
    fibre K (value z) ∈ sections (reduceMarks constantCoeff b) D :=
  extending_special D b ((extends_iff _).mpr ⟨z,rfl⟩)

theorem section_cancel {f s r : R K} {A B : Div} {a c : ℕ} (d : 0 ≤ D.1)
    (F : Actual v A f) (S : Actual v B s)
    (h : f^a * s^c * r ∈ sections v D) :
    r ∈ sections v (D - (a • A + c • B)) :=
  ((F.power a).mul (S.power c)).divide d h

end
end EPI.Incidence.Coble.TwoWeights
