import BiranIIInterpolation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 4.7: exact normalized triangular costs, and the
converse subquadratic estimate on the literal fixed marked plane
kernel from its genuine degree-growth bound under real nefness. -/
namespace BiranII
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem original_jetLength_normalized_limit
    {J : Type v} [Fintype J] (R : ℕ → ℝ)
    (n : ℕ → J → ℕ) (w : J → ℝ)
    (hR : Tendsto R atTop atTop)
    (hn : ∀ i, Tendsto (fun j => (n j i : ℝ)/R j) atTop (𝓝 (w i))) :
    Tendsto (fun j => (jetLength (n j) : ℝ)/(R j)^2)
      atTop (𝓝 ((∑ i,w i^2)/2)) := by
  classical
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hEach (i : J) : Tendsto (fun j => (tri (n j i) : ℝ)/(R j)^2)
      atTop (𝓝 ((w i)^2/2)) := by
    have h := (((hn i).pow 2).add ((hn i).mul hInv)).div_const 2
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
    have ht : 2*(tri (n j i) : ℝ) = (n j i : ℝ)*((n j i : ℝ)+1) := by
      exact_mod_cast tri_double (n j i)
    field_simp [hj.ne']
    nlinarith only [ht]
  simpa only [jetLength,Nat.cast_sum,Finset.sum_div] using
    tendsto_finsetSum Finset.univ (fun i _ => hEach i)

theorem original_planeDim_subquadratic_from_real_degree_bound
    {K : Type u} [Field K] {J : Type v} [Fintype J]
    (p : J → K × K) (w : J → ℝ)
    (hIso : (∑ i,w i^2)=1)
    (hBound : ∀ (d j : ℕ) (m : J → ℕ),
      (d : ℝ)-∑ i,w i*(m i : ℝ) < (j : ℝ) → planeDim m p (d+1) ≤ j*(d+1))
    (R : ℕ → ℝ) (d : ℕ → ℕ) (m : ℕ → J → ℕ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1))
    (hm : ∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i))) :
    Tendsto (fun j => (planeDim (m j) p (d j+1) : ℝ)/(R j)^2)
      atTop (𝓝 0) := by
  classical
  let δ (j : ℕ) : ℝ := (d j : ℝ)-∑ i,w i*(m j i : ℝ)
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hSum : Tendsto (fun j => (∑ i,w i*(m j i : ℝ))/R j)
      atTop (𝓝 (∑ i,w i*w i)) := by
    simpa only [Finset.sum_div,mul_div_assoc] using
      tendsto_finsetSum Finset.univ (fun i _ => (hm i).const_mul (w i))
  have hDelta : Tendsto (fun j => δ j/R j) atTop (𝓝 0) := by
    simpa only [δ,sub_div,← pow_two,hIso,sub_self] using hd.sub hSum
  have hAbs : Tendsto (fun j => |δ j|/R j) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hDelta
    change Tendsto (fun j => |δ j/R j|) atTop (𝓝 |(0 : ℝ)|) at h
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
    rw [abs_div,abs_of_pos hj]
  have hTwo : Tendsto (fun j => (2 : ℝ)/R j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul 2
  have hDplus : Tendsto (fun j => ((d j : ℝ)+1)/R j) atTop (𝓝 1) := by
    simpa only [add_div,one_div,add_zero] using hd.add hInv
  have hUp : Tendsto
      (fun j => (|δ j|/R j+2/R j)*(((d j : ℝ)+1)/R j)) atTop (𝓝 0) := by
    simpa using (hAbs.add hTwo).mul hDplus
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Filter.Eventually.of_forall (fun j => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · apply Filter.Eventually.of_forall
    intro j
    let b : ℕ := ⌈|δ j|⌉₊+1
    have hb : δ j < (b : ℝ) := by
      have h := (le_abs_self (δ j)).trans (Nat.le_ceil |δ j|)
      change δ j < ((⌈|δ j|⌉₊+1 : ℕ) : ℝ)
      push_cast
      linarith only [h]
    have hB : (b : ℝ) ≤ |δ j|+2 := by
      have h := Nat.ceil_lt_add_one (abs_nonneg (δ j))
      change ((⌈|δ j|⌉₊+1 : ℕ) : ℝ) ≤ |δ j|+2
      push_cast
      linarith only [h]
    have h0 : (planeDim (m j) p (d j+1) : ℝ) ≤ (b : ℝ)*((d j : ℝ)+1) := by
      have h := hBound (d j) b (m j) hb
      exact_mod_cast h
    have hP := h0.trans (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (d j : ℝ)+1))
    calc
      _ ≤ ((|δ j|+2)*((d j : ℝ)+1))/(R j)^2 :=
        div_le_div_of_nonneg_right hP (sq_nonneg _)
      _ = _ := by simp only [div_eq_mul_inv]; ring

end
end BiranII
