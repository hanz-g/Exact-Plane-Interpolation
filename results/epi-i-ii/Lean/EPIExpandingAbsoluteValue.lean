import EPI.PeriodNorm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-! Every nonzero, nontorsion element of a number field expands for some absolute value. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open IsDedekindDomain NumberField
open scoped NNReal
variable {K : Type*} [Field K] [NumberField K] {x : K}

def arch (f : K →+* ℂ) : AbsoluteValue K ℝ where
  toFun a := ‖f a‖
  map_mul' a b := by rw [map_mul,norm_mul]
  nonneg' a := norm_nonneg _
  eq_zero' a := by rw [norm_eq_zero,map_eq_zero_iff f f.injective]
  add_le' a b := by rw [map_add]; exact norm_add_le _ _

theorem integral_if_bounded (h : ∀ v : AbsoluteValue K ℝ, v x ≤ 1) : IsIntegral ℤ x := by
  suffices t : x ∈ (algebraMap (𝓞 K) K).range by
    obtain ⟨y,rfl⟩ := t
    exact y.property
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  by_contra! b
  have s : 1 < (2:ℝ≥0) := by norm_num
  have f := h (v.adicAbv s)
  rw [HeightOneSpectrum.adicAbv_apply] at f
  have g := WithZeroMulInt.toNNReal_strictMono s b
  have r : (1:ℝ≥0) < WithZeroMulInt.toNNReal (ne_zero_of_lt s) (v.valuation K x) := by
    simpa using g
  exact (not_le_of_gt (show (1:ℝ) < _ from NNReal.coe_lt_coe.mpr r)) f

theorem expanding (a : x ≠ 0) (w : ∀ n : ℕ, 0 < n → x^n ≠ 1) :
    ∃ v : AbsoluteValue K ℝ, 1 < v x := by
  by_contra! h
  obtain ⟨n,t,e⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ a
    (integral_if_bounded h) (fun f => h (arch f))
  exact w n t e

end
end EPI.Elliptic
