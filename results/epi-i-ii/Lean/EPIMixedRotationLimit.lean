import EPIMixedIrrationalBlocks
import Mathlib.Analysis.SpecificLimits.Basic

/-! The bound from I §12 implies the averaging statement in §4.3
for arbitrary lengths tending to infinity and varying slopes. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

theorem step_small {x : ℝ} (hx : Irrational x) (u : 0 ≤ x) {ε : ℝ} (e : 0 < ε) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ per_term p q x < ε := by
  obtain ⟨N,h⟩ := exists_nat_gt (1/ε)
  obtain ⟨p,q,j,c,t⟩ := long_blocks hx u N
  have d : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have b : (0:ℝ) < q := by linarith
  have k : (1:ℝ) / q < ε := (div_lt_comm₀ b e).mpr (h.trans (Nat.cast_lt.mpr j))
  refine ⟨p,q,by omega,c,lt_of_le_of_lt ?_ k⟩
  unfold per_term
  calc
    _ ≤ 1/(2*(q:ℝ)) + q * (1/(q:ℝ)^2)/2 := by
      gcongr
      · linarith
    _ = _ := by field_simp; ring

theorem moving_average {ι : Type*} {l : Filter ι} {n : ι → ℕ} {z : ι → ℝ} {x : ℝ}
    (hn : Tendsto n l atTop) (hz : Tendsto z l (𝓝 x)) (hx : Irrational x) (u : 0 ≤ x) :
    Tendsto (fun i => discrepancy (n i) (z i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨p,q,d,c,t⟩ := step_small hx u e
  let B (i : ι) := 1/(2*(q:ℝ)) + (q-1)/2 * (|z i-(p:ℝ)/q| + 1/(n i:ℝ))
  have h : Tendsto B l (𝓝 (per_term p q x)) := by
    have r := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hn
    have a := ((hz.sub_const ((p:ℝ)/q)).abs.add r).const_mul (((q:ℝ)-1)/2)
    simpa only [B,Function.comp_def,add_zero,per_term,div_mul_eq_mul_div] using
      a.const_add (1/(2*(q:ℝ)))
  filter_upwards [h.eventually (gt_mem_nhds t),hn.eventually (eventually_gt_atTop 0)] with i a b
  rw [Real.dist_eq,sub_zero]
  exact (discrepancy_bound c d b _).trans_lt a

end
end EPI.Mixed
