import EPIMixedFastShare

/-! Strict speed inequalities, including the unit gap needed by the slow calculation. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

structure Contact (P : Powers) (z : ℚ) : Prop where
  left : 1 < P.a
  right : 1 < P.b
  high : P.b.toNat < z.den
  lower : 1/3 < (z:ℝ)
  upper : (z:ℝ) < 1/2
  mid : (P.a:ℝ)/2 < (z:ℝ)*P.b
  gap : (z:ℝ)*P.b < (P.a:ℝ)-1

theorem Contact.numerator {P : Powers} {z : ℚ} (t : Contact P z) :
    0 < z.num.toNat ∧ (z.num.toNat:ℝ)/z.den = (z:ℝ) := by
  have b : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith [t.lower])
  have d := Rat.num_pos.mpr b
  exact ⟨by omega,by rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg d.le]⟩

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

variable {P : ι → Powers}

theorem Tends.contact (h : Tends l y m) (p : Near l P m) :
    ∀ᶠ i in l, Contact (P i) ((y i).velocity (P i)) := by
  have z := h.velocity p
  have w := z.mul p.ratio
  have j := w.add (tendsto_inv_atTop_zero.comp p.a_top)
  rw [add_zero] at j
  obtain ⟨u,v,r,s⟩ := speed_margins
  filter_upwards [p.a_top.eventually (eventually_gt_atTop 1),
    p.b_top.eventually (eventually_gt_atTop 1),z.eventually (lt_mem_nhds u),
    z.eventually_lt_const v,w.eventually (lt_mem_nhds r),j.eventually_lt_const s]
    with i ha hb l t c d
  have a : 0 < ((P i).a:ℝ) := by linarith
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,
    ((y i).velocity_spec (P i)).2.2,l,t,?_,?_⟩
  · change 1/2 < _ * ((P i).b/((P i).a:ℝ)) at c
    rw [← mul_div_assoc,lt_div_iff₀ a] at c
    linarith
  · change _ * ((P i).b/((P i).a:ℝ)) + ((P i).a:ℝ)⁻¹ < 1 at d
    rw [← mul_div_assoc,← one_div,← add_div,div_lt_iff₀ a] at d
    linarith

end
end EPI.Mixed
