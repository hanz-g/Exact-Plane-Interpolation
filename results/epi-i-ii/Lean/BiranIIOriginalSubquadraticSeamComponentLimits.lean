import BiranIIAdjacent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact normalized estimates for the original finite gluing proof, Corollary 4.7. The inputs
below are the two actual finite seam inequalities and the literal costs consisting of the
triangular sum of each original block. No rank or nef conclusion is built into the analytic
step. -/
namespace BiranII
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem original_subquadratic_twist_linear_error
    {J : Type v} [Fintype J]
    (R : ℕ → ℝ) (n : ℕ → J → ℕ) (k M : ℕ → ℕ) (t : ℝ)
    (hR : Tendsto R atTop atTop)
    (hM : Tendsto (fun j => (M j : ℝ)/(R j)^2) atTop (𝓝 0))
    (hT : Tendsto (fun j => (jetLength (n j) : ℝ)/(R j)^2) atTop (𝓝 t))
    (hβ : ∀ j, tri (k j) ≤ jetLength (n j) + M j) :
    Tendsto (fun j => (k j : ℝ)/(R j)^2) atTop (𝓝 0) := by
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hCost : Tendsto
      (fun j => 2*((M j : ℝ)/(R j)^2+(jetLength (n j) : ℝ)/(R j)^2))
      atTop (𝓝 (2*t)) := by
    simpa using (hM.add hT).const_mul 2
  have hUp : Tendsto (fun j => (2*t+2)*(R j)⁻¹) atTop (𝓝 0) := by
    simpa using hInv.const_mul (2*t+2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Filter.Eventually.of_forall (fun j => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · filter_upwards [hR.eventually (eventually_gt_atTop 0),
      hCost.eventually (eventually_lt_nhds (show 2*t < 2*t+1 by linarith))] with j hj hc
    have htri : 2*(tri (k j) : ℝ) = (k j : ℝ)*((k j : ℝ)+1) := by
      exact_mod_cast tri_double (k j)
    have hb : (tri (k j) : ℝ) ≤ (jetLength (n j) : ℝ)+(M j : ℝ) := by
      exact_mod_cast hβ j
    have hn : 0 ≤ (k j : ℝ) := Nat.cast_nonneg _
    have hsq : (k j : ℝ)^2 ≤ 2*((M j : ℝ)+(jetLength (n j) : ℝ)) := by
      nlinarith only [htri,hb,hn]
    have hs : ((k j : ℝ)/R j)^2 ≤
        2*((M j : ℝ)/(R j)^2+(jetLength (n j) : ℝ)/(R j)^2) := by
      rw [div_pow]
      calc
        _ ≤ (2*((M j : ℝ)+(jetLength (n j) : ℝ)))/(R j)^2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = _ := by ring
    have hlin : (k j : ℝ)/R j ≤ 2*t+2 := by
      nlinarith only [hs,hc,sq_nonneg (((k j : ℝ)/R j)-(1/2 : ℝ))]
    calc
      _ = ((k j : ℝ)/R j)/R j := by rw [div_div,pow_two]
      _ ≤ (2*t+2)/R j := div_le_div_of_nonneg_right hlin hj.le
      _ = _ := div_eq_mul_inv _ _

theorem original_subquadratic_seam_component_limits
    {I : Type u} [Fintype I] {J : I → Type v} [∀ i, Fintype (J i)]
    (R : ℕ → ℝ) (n : ℕ → ∀ i, J i → ℕ)
    (k hInner : ℕ → I → ℕ) (hOuter M : ℕ → ℕ) (t : I → ℝ)
    (hR : Tendsto R atTop atTop)
    (hM : Tendsto (fun j => (M j : ℝ)/(R j)^2) atTop (𝓝 0))
    (hT : ∀ i, Tendsto (fun j => (jetLength (n j i) : ℝ)/(R j)^2) atTop (𝓝 (t i)))
    (hβ : ∀ j i, tri (k j i) ≤ jetLength (n j i) + M j)
    (hSeam : ∀ j, hOuter j + ∑ i,hInner j i ≤ M j + ∑ i,(k j i+1)) :
    (∀ i, Tendsto (fun j => (k j i : ℝ)/(R j)^2) atTop (𝓝 0)) ∧
    Tendsto (fun j => ((∑ i, (k j i + 1) : ℕ) : ℝ)/(R j)^2) atTop (𝓝 0) ∧
    Tendsto (fun j => (hOuter j : ℝ)/(R j)^2) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun j => (hInner j i : ℝ)/(R j)^2) atTop (𝓝 0) := by
  classical
  have hK (i : I) : Tendsto (fun j => (k j i : ℝ)/(R j)^2) atTop (𝓝 0) :=
    original_subquadratic_twist_linear_error R (fun j => n j i)
      (fun j => k j i) M (t i) hR hM (hT i) (fun j => hβ j i)
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hOne : Tendsto (fun j => (1 : ℝ)/(R j)^2) atTop (𝓝 0) := by
    simpa [one_div,inv_pow] using hInv.pow 2
  have hK1 (i : I) : Tendsto (fun j => ((k j i+1 : ℕ) : ℝ)/(R j)^2) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using (hK i).add hOne
  have hC : Tendsto (fun j => ((∑ i, (k j i + 1) : ℕ) : ℝ)/(R j)^2) atTop (𝓝 0) := by
    simpa only [Nat.cast_sum,Finset.sum_div,Finset.sum_const_zero]
      using tendsto_finsetSum Finset.univ (fun i _ => hK1 i)
  have hUp : Tendsto
      (fun j => (M j : ℝ)/(R j)^2+((∑ i, (k j i + 1) : ℕ) : ℝ)/(R j)^2)
      atTop (𝓝 0) := by simpa using hM.add hC
  have hComp (a : ℕ → ℕ) (ha : ∀ j, a j ≤ hOuter j + ∑ i,hInner j i) :
      Tendsto (fun j => (a j : ℝ)/(R j)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    · exact Filter.Eventually.of_forall (fun j => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · apply Filter.Eventually.of_forall
      intro j
      have h : (a j : ℝ) ≤ (M j : ℝ)+((∑ i, (k j i + 1) : ℕ) : ℝ) := by
        exact_mod_cast (ha j).trans (hSeam j)
      rw [← add_div]
      exact div_le_div_of_nonneg_right h (sq_nonneg _)
  refine ⟨hK,hC,hComp hOuter (fun _ => by omega),?_⟩
  intro i
  apply hComp (fun j => hInner j i)
  intro j
  have hl := Finset.single_le_sum (fun l _ => Nat.zero_le (hInner j l))
    (Finset.mem_univ i)
  omega

end
end BiranII
