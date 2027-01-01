import EPIMixedVaryingContact
import EPIMixedDeficitSplit

/-! The limiting fast share in Proposition 4.1, without an extra rate of convergence. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

variable {P : ι → Powers}

theorem nat_top {a : ι → ℤ} (h : Tendsto (fun i => (a i:ℝ)) l atTop) :
    Tendsto (fun i => (a i).toNat) l atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (n:ℝ))] with i t
  have : (n:ℤ) ≤ a i := by exact_mod_cast t
  omega

theorem Tends.average (h : Tends l y m) (p : Near l P m) :
    Tendsto (fun i => discrepancy (P i).b.toNat ((y i).velocity (P i))) l (𝓝 0) :=
  moving_average (nat_top p.b_top) (h.velocity p) irrational_Z (by linarith [speed_margins.1])

theorem Tends.fast_limit (h : Tends l y m) (p : Near l P m) :
    Tendsto (fun i => ((y i).ef (P i) ((y i).velocity (P i)):ℝ)/(P i).a) l (𝓝 share) := by
  have z := h.velocity p
  have t := (((((z.mul (p.ratio.pow 2)).div_const 2).const_add 1).sub
    (((z.const_sub 1).mul p.ratio).div_const 2)).sub (p.nominal y)).sub
    (p.ratio.mul (h.average p))
  rw [mul_zero,sub_zero,show 1+Z*U^2/2-(1-Z)*U/2-aim = share from share_eq.symm] at t
  apply t.congr'
  filter_upwards [p.a_top.eventually (eventually_gt_atTop 0),
    p.b_top.eventually (eventually_ge_atTop 0)] with i ha hb
  exact ((y i).fast_identity (P i) _ (by exact_mod_cast ha) (by exact_mod_cast hb)).symm

theorem Tends.fast_scale (h : Tends l y m) (p : Near l P m) :
    Tendsto (fun i => ((y i).ef (P i) ((y i).velocity (P i)):ℝ)/m i) l (𝓝 (share*α)) := by
  apply ((h.fast_limit p).mul p.a).congr'
  filter_upwards [p.a_top.eventually (eventually_gt_atTop 0)] with i hi
  rw [← mul_div_assoc,div_mul_cancel₀ _ hi.ne']

end
end EPI.Mixed
