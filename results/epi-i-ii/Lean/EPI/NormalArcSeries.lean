import EPI.NormalArcCusp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! The local base K[[t]] and its canonical first-order parameter over any embedding of K[[t]] into a field. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {σ : PowerSeries K →+* L}

def seriesPlace (h : Function.Injective σ) : Place (PowerSeries K) K L where
  special := PowerSeries.constantCoeff
  generic := σ
  onto a := ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩
  inj := h
  unit _ z := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr z)

def twoDigits (K : Type*) [Field K] : PowerSeries K →+* D K where
  toFun f := jet (PowerSeries.constantCoeff f) (PowerSeries.coeff 1 f)
  map_zero' := by simp only [map_zero]; rfl
  map_one' := by simp only [map_one,PowerSeries.coeff_one]; simp; rfl
  map_add' a b := by simp only [map_add]; rfl
  map_mul' a b := by
    rw [map_mul,PowerSeries.coeff_one_mul,jet_mul]
    congr 1
    ring

theorem step_ne (h : Function.Injective σ) : σ PowerSeries.X ≠ 0 :=
  fun t => PowerSeries.X_ne_zero (h (t.trans (map_zero _).symm))

def seriesArc (h : Function.Injective σ) : Arc (seriesPlace h) where
  first := twoDigits K
  value _ := rfl
  step := σ PowerSeries.X
  nonzero := step_ne h
  divide a z := by
    obtain ⟨b,rfl⟩ := PowerSeries.X_dvd_iff.mpr z
    refine ⟨b,?_,?_⟩
    · change PowerSeries.constantCoeff b = PowerSeries.coeff (0+1) (PowerSeries.X*b)
      rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff]
    · change σ b = (σ PowerSeries.X)⁻¹ * σ (PowerSeries.X*b)
      rw [map_mul,inv_mul_cancel_left₀ (step_ne h)]

abbrev Laurent (K : Type*) [Field K] := FractionRing (PowerSeries K)

theorem laurent_inj (K : Type*) [Field K] :
    Function.Injective (algebraMap (PowerSeries K) (Laurent K)) :=
  IsFractionRing.injective _ _

end
end EPI.Incidence.Coble.Normal
