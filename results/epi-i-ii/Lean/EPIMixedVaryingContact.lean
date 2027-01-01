import EPIMixedNominalSpeed

/-! The same rational speeds satisfy the denominator bound and hit the desired limit. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def Data.error (y : Data) (P : Powers) := (y.velocity P:ℝ)-y.centreSpeed P

theorem Data.error_bounds (y : Data) (P : Powers) (h : 1 < (P.a:ℝ)) :
    0 ≤ y.error P ∧ y.error P ≤ (P.a:ℝ)⁻¹ ∧
    0 ≤ y.error P * (P.a - (1:ℝ)) ∧ y.error P * (P.a - (1:ℝ)) ≤ (P.a:ℝ)⁻¹ := by
  have p : 0 < (P.a:ℝ) := by linarith
  obtain ⟨a,b,_⟩ := y.velocity_spec P
  have r : y.error P ≤ 1/((P.a:ℝ)^2+1) := by unfold error; linarith
  have t : 0 ≤ y.error P := sub_nonneg.mpr a.le
  have u : y.error P * (P.a:ℝ) ≤ (P.a:ℝ)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_right r p.le) ?_
    rw [← one_div (P.a:ℝ),div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) p]
    nlinarith
  exact ⟨t,by nlinarith,mul_nonneg t (by linarith),by nlinarith⟩

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

variable {P : ι → Powers}

theorem Tends.velocity (h : Tends l y m) (p : Near l P m) :
    Tendsto (fun i => ((y i).velocity (P i):ℝ)) l (𝓝 Z) := by
  have u : Tendsto (fun i => (y i).error (P i)) l (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp p.a_top) <;>
      filter_upwards [p.a_top.eventually (eventually_gt_atTop 1)] with i a
    · exact ((y i).error_bounds _ a).1
    · exact ((y i).error_bounds _ a).2.1
  simpa only [Data.error,sub_add_cancel,zero_add] using u.add (h.speed_centre p)

theorem Near.nominal (p : Near l P m) (y : ι → Data) :
    Tendsto (fun i => (y i).nominal (P i) ((y i).velocity (P i))) l (𝓝 aim) := by
  have u : Tendsto (fun i => (y i).error (P i) * ((P i).a - (1:ℝ))) l (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp p.a_top) <;>
      filter_upwards [p.a_top.eventually (eventually_gt_atTop 1)] with i a
    · exact ((y i).error_bounds _ a).2.2.1
    · exact ((y i).error_bounds _ a).2.2.2
  have f := ((u.mul (p.ratio.pow 2)).div_const 2).const_sub aim
  rw [zero_mul,zero_div,sub_zero] at f
  apply f.congr'
  filter_upwards [p.a_top.eventually (eventually_gt_atTop 1),
    p.ratio.eventually (lt_mem_nhds ratio_pos)] with i a b
  exact ((y i).displacement _ a b _).symm

end
end EPI.Mixed
