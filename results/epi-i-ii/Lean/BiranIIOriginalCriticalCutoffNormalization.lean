import BiranIIAdjacent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The actual two critical degrees for the same original ordinary
order list differ from its Euclidean order norm by a bounded quantity.
These are the cutoffs of BiranII.critical, not a new rank definition. -/
namespace BiranII.JointOrdinary
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem original_critical_cutoff_radius_bounds {n : ℕ}
    (m : Fin n → ℕ) (k : ℕ) (hc : BiranII.critical (BiranII.jetLength m) k) :
    let R := Real.sqrt (∑ i, (m i : ℝ)^2)
    R - 2 < (k : ℝ) ∧ (k : ℝ) ≤ R + (n : ℝ) := by
  classical
  intro R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hQ : R^2 = ∑ i, (m i : ℝ)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (m i : ℝ))
  have hDouble : 2 * BiranII.jetLength m = ∑ i, m i * (m i+1) := by
    rw [BiranII.jetLength,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => BiranII.tri_double (m i)
  have hT := congrArg (fun x : ℕ => (x : ℝ)) hDouble
  push_cast at hT
  simp only [mul_add,mul_one,← pow_two,Finset.sum_add_distrib] at hT
  rw [← hQ] at hT
  have hLowNat : 2 * BiranII.tri k ≤ 2 * BiranII.jetLength m :=
    Nat.mul_le_mul_left 2 hc.1
  have hHighNat : 2 * BiranII.jetLength m < 2 * BiranII.tri (k+1) :=
    Nat.mul_lt_mul_of_pos_left hc.2 (by decide)
  rw [BiranII.tri_double] at hLowNat hHighNat
  have hLow : (k : ℝ) * ((k : ℝ)+1) ≤ 2 * (BiranII.jetLength m : ℝ) := by
    exact_mod_cast hLowNat
  have hHigh : 2 * (BiranII.jetLength m : ℝ) < ((k : ℝ)+1)*((k : ℝ)+1+1) := by
    exact_mod_cast hHighNat
  have hM (i : Fin n) : (m i : ℝ) ≤ R := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ (m i : ℝ)) hR).mp
    rw [hQ]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)
  have hSN : 0 ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hSU : (∑ i, (m i : ℝ)) ≤ (n : ℝ)*R := by
    calc
      (∑ i, (m i : ℝ)) ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => hM i
      _ = (n : ℝ)*R := by simp
  have hK : 0 ≤ (k : ℝ) := by positivity
  have hN : 0 ≤ (n : ℝ) := by positivity
  constructor
  · have hSq : R^2 < ((k : ℝ)+2)^2 := by
      nlinarith only [hT,hHigh,hSN,hK]
    have hh := (sq_lt_sq₀ hR (by positivity : 0 ≤ (k : ℝ)+2)).mp hSq
    linarith only [hh]
  · apply (sq_le_sq₀ hK (add_nonneg hR hN)).mp
    nlinarith only [hT,hLow,hSU,hK,mul_nonneg hN hR,sq_nonneg (n : ℝ)]

theorem original_critical_cutoff_normalization {n : ℕ}
    (m : ℕ → Fin n → ℕ) (k : ℕ → ℕ)
    (hc : ∀ j, BiranII.critical (BiranII.jetLength (m j)) (k j)) :
    let R (j : ℕ) := Real.sqrt (∑ i, (m j i : ℝ)^2)
    Tendsto R atTop atTop →
      Tendsto (fun j => (k j : ℝ)/R j) atTop (𝓝 1) ∧
      Tendsto (fun j => ((k j : ℝ)-1)/R j) atTop (𝓝 1) := by
  intro R hR
  have hB (j : ℕ) : R j - 2 < (k j : ℝ) ∧ (k j : ℝ) ≤ R j + (n : ℝ) :=
    original_critical_cutoff_radius_bounds (m j) (k j) (hc j)
  let C : ℝ := (n : ℝ)+3
  have hN : 0 ≤ (n : ℝ) := by positivity
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hConst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hErr : Tendsto (fun j => C/R j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hConst.mul hInv
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hLo : Tendsto (fun j => 1-C/R j) atTop (𝓝 1) := by
    simpa only [sub_zero] using hOne.sub hErr
  have hHi : Tendsto (fun j => 1+C/R j) atTop (𝓝 1) := by
    simpa only [add_zero] using hOne.add hErr
  have hPos : ∀ᶠ j in atTop, 0 < R j := hR.eventually (eventually_gt_atTop (0 : ℝ))
  have hSqueeze (a : ℕ → ℝ) (ha : ∀ j, R j-C ≤ a j ∧ a j ≤ R j+C) :
      Tendsto (fun j => a j/R j) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
    · filter_upwards [hPos] with j hj
      have h := div_le_div_of_nonneg_right (ha j).1 hj.le
      simpa only [sub_div,div_self hj.ne'] using h
    · filter_upwards [hPos] with j hj
      have h := div_le_div_of_nonneg_right (ha j).2 hj.le
      simpa only [add_div,div_self hj.ne'] using h
  constructor
  · apply hSqueeze
    intro j
    have h := hB j
    dsimp only [C]
    constructor <;> linarith only [h.1,h.2,hN]
  · apply hSqueeze
    intro j
    have h := hB j
    dsimp only [C]
    constructor <;> linarith only [h.1,h.2,hN]

end
end BiranII.JointOrdinary
