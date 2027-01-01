import EPIPaperIActualInitialWeightIdeals
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! Images of the very same weighted ideals in a completed crossing chart.
This does not assume that their push-forward is the whole supported-series
ideal, and no geometric coordinate map is constructed here. -/

namespace EPIPaperI.ActualWeightToCompletedSupport
open MvPowerSeries EPIPaperI.ActualInitialWeightIdeals
open Finset (mem_antidiagonal)

variable {σ k : Type*} [CommRing k]

private def lowCoefficientIdeal (i j : σ) (ν w : ℕ) : Ideal (MvPowerSeries σ k) where
  carrier := {F | ∀ d : σ →₀ ℕ, ν * d i + d j < w → coeff d F = 0}
  zero_mem' d _ := coeff_zero d
  add_mem' := by
    intro f g hf hg d hd
    exact Eq.trans ((coeff d).map_add f g) (by rw [hf d hd, hg d hd, add_zero])
  smul_mem' := by
    classical
    intro f g hg d hd
    change coeff d (f * g) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, b⟩ hab
    have he : a + b = d := mem_antidiagonal.mp hab
    have hb (l : σ) : b l ≤ d l := by
      rw [← he, Finsupp.add_apply]
      exact Nat.le_add_left _ _
    have hw : ν * b i + b j ≤ ν * d i + d j :=
      Nat.add_le_add (Nat.mul_le_mul_left ν (hb i)) (hb j)
    rw [hg b (Nat.lt_of_le_of_lt hw hd), mul_zero]

private theorem generator_mem_lowCoefficientIdeal
    {i j : σ} (hij : i ≠ j) (ν w a b : ℕ) (hw : w ≤ ν * a + b) :
    (X i : MvPowerSeries σ k) ^ a * X j ^ b ∈ lowCoefficientIdeal i j ν w := by
  classical
  intro d hd
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
  apply coeff_monomial_ne
  intro he
  rw [he] at hd
  have hh : ν * a + b < w := by
    simpa [Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij] using hd
  exact (Nat.not_lt_of_ge hw) hh

/-- An original local germ in its actual weighted ideal has no coefficient
below weight w once transported by the specified true coordinate map. -/
theorem actual_weight_support
    {A : Type*} [CommRing A] (e : A →+* MvPowerSeries σ k)
    {x t f : A} {i j : σ} (hij : i ≠ j) (hx : e x = X i) (ht : e t = X j)
    (ν w : ℕ) (hf : f ∈ initialWeightIdeal x t ν w)
    (d : σ →₀ ℕ) (hd : ν * d i + d j < w) : coeff d (e f) = 0 := by
  have hle : initialWeightIdeal x t ν w ≤
      Ideal.comap e (lowCoefficientIdeal (k := k) i j ν w) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, b, hw, rfl⟩
    change e (x ^ a * t ^ b) ∈ lowCoefficientIdeal i j ν w
    rw [map_mul, map_pow, map_pow, hx, ht]
    exact generator_mem_lowCoefficientIdeal hij ν w a b hw
  have he : e f ∈ lowCoefficientIdeal i j ν w := hle hf
  exact he d hd

/-- Enforce the two different weights on nonzero coefficients of ONE section.
The order is exactly (the shared t, the fast equation, the slow equation). -/
theorem same_section_joint_completed_support
    {A : Type*} [CommRing A] (e : A →+* MvPowerSeries (Fin 3) k)
    {xf xs t f : A} (hxf : e xf = X 1) (hxs : e xs = X 2) (ht : e t = X 0)
    (p q wf ws : ℕ)
    (hf : f ∈ initialWeightIdeal xf t q wf) (hs : f ∈ initialWeightIdeal xs t p ws)
    (d : Fin 3 →₀ ℕ) (hd : coeff d (e f) ≠ 0) :
    wf ≤ q * d 1 + d 0 ∧ ws ≤ p * d 2 + d 0 := by
  constructor
  · exact Nat.le_of_not_gt (fun h =>
      hd (actual_weight_support e (by decide) hxf ht q wf hf d h))
  · exact Nat.le_of_not_gt (fun h =>
      hd (actual_weight_support e (by decide) hxs ht p ws hs d h))

end EPIPaperI.ActualWeightToCompletedSupport
