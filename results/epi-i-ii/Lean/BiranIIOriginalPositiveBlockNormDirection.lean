import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Corollary 4.7: the original norm and unit direction of each
nonempty positive-weight block follow from the original total
normalization. The scale is not a new independent limit premise. -/
namespace BiranII
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe v

theorem original_positive_block_norm_direction
    {J : Type v} [Fintype J] [Nonempty J]
    (R : ℕ → ℝ) (n : ℕ → J → ℕ) (u : J → ℝ)
    (hR : Tendsto R atTop atTop)
    (hu : ∀ i, 0 < u i)
    (hn : ∀ i, Tendsto (fun j => (n j i : ℝ)/R j) atTop (𝓝 (u i))) :
    let x (j : ℕ) := Real.sqrt (∑ i,(n j i : ℝ)^2)
    let lam := Real.sqrt (∑ i,u i^2)
    0 < lam ∧ Tendsto (fun j => x j/R j) atTop (𝓝 lam) ∧
    Tendsto x atTop atTop ∧
    (∀ i, Tendsto (fun j => (n j i : ℝ)/x j) atTop (𝓝 (u i/lam))) ∧
    (∑ i,(u i/lam)^2)=1 := by
  classical
  intro x lam
  have hnonneg : 0 ≤ ∑ i,u i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  let i₀ : J := Classical.choice inferInstance
  have hpos : 0 < ∑ i,u i^2 :=
    (sq_pos_of_pos (hu i₀)).trans_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ i₀))
  have hLam : 0 < lam := Real.sqrt_pos.2 hpos
  have hS : Tendsto (fun j => ∑ i,((n j i : ℝ)/R j)^2)
      atTop (𝓝 (∑ i,u i^2)) :=
    tendsto_finsetSum Finset.univ (fun i _ => (hn i).pow 2)
  have hs := (Real.continuous_sqrt.tendsto (∑ i,u i^2)).comp hS
  change Tendsto (fun j => Real.sqrt (∑ i,((n j i : ℝ)/R j)^2)) atTop (𝓝 lam) at hs
  have hRate : Tendsto (fun j => x j/R j) atTop (𝓝 lam) := by
    refine hs.congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
    have he : (∑ i,((n j i : ℝ)/R j)^2) = (∑ i,(n j i : ℝ)^2)/(R j)^2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => div_pow _ _ _)
    change Real.sqrt (∑ i,((n j i : ℝ)/R j)^2) =
      Real.sqrt (∑ i,(n j i : ℝ)^2)/R j
    rw [he,Real.sqrt_div (Finset.sum_nonneg (fun i _ => sq_nonneg (n j i : ℝ))),
      Real.sqrt_sq_eq_abs,abs_of_pos hj]
  have hX : Tendsto x atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hRate.eventually (eventually_gt_nhds (show lam/2 < lam by linarith)),
      hR.eventually (eventually_gt_atTop (max (2*b/lam) 0))] with j hj hr
    have hrpos : 0 < R j := (le_max_right _ _).trans_lt hr
    have hA := (lt_div_iff₀ hrpos).mp hj
    have hB := (div_lt_iff₀ hLam).mp ((le_max_left (2*b/lam) (0 : ℝ)).trans_lt hr)
    nlinarith only [hA,hB]
  have hV (i : J) : Tendsto (fun j => (n j i : ℝ)/x j) atTop (𝓝 (u i/lam)) := by
    refine ((hn i).div hRate hLam.ne').congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
    change ((n j i : ℝ)/R j)/(x j/R j) = (n j i : ℝ)/x j
    exact div_div_div_cancel_right₀ hj.ne' _ _
  refine ⟨hLam,hRate,hX,hV,?_⟩
  have hSquare : lam^2=∑ i,u i^2 := Real.sq_sqrt hnonneg
  calc
    _ = ∑ i,(u i)^2/lam^2 :=
      Finset.sum_congr rfl (fun i _ => div_pow _ _ _)
    _ = (∑ i,u i^2)/lam^2 := by rw [Finset.sum_div]
    _ = 1 := by rw [hSquare]; exact div_self (ne_of_gt hpos)

end
end BiranII
