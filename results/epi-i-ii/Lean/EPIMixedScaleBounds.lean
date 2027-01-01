import EPIMixedAdjacentPowers

/-! Uniform control for either lattice choice, including choices varying with the index. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

theorem bounded_times_zero {f g : ι → ℝ} {M : ℝ} (b : ∀ i, |f i| ≤ M)
    (t : Tendsto g l (𝓝 0)) : Tendsto (fun i => f i * g i) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun i => abs_nonneg _) (g:=fun i => M*|g i|)
    (fun i => by rw [Function.comp_apply,abs_mul]; exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _))
    (by simpa using t.abs.const_mul M)

theorem scale_shift {a b : ι → ℝ} {M c : ℝ} (bound : ∀ i, |a i - b i| ≤ M)
    (t : Tendsto (fun i => (m i)⁻¹) l (𝓝 0)) (h : Tendsto (fun i => b i / m i) l (𝓝 c)) :
    Tendsto (fun i => a i / m i) l (𝓝 c) := by
  have k := (bounded_times_zero (f:=fun i => a i - b i) bound t).add h
  rw [zero_add] at k
  exact k.congr (fun i => by rw [← div_eq_mul_inv,sub_div,sub_add_cancel])

structure Near {ι : Type*} (l : Filter ι) (P : ι → Powers) (m : ι → ℝ) : Prop where
  grows : Tendsto m l atTop
  a : Tendsto (fun i => (P i).a / m i) l (𝓝 α)
  b : Tendsto (fun i => (P i).b / m i) l (𝓝 β)

theorem Tends.near (h : Tends l y m) (j : ι → Bool) :
    Near l (fun i => (y i).pick (m i) (j i)) m := by
  refine ⟨h.grows,?_,?_⟩
  · exact scale_shift (b:=fun i => (y i).left (m i))
      (fun i => ((y i).bounded (m i) (j i)).1) h.inv h.left
  · exact scale_shift (b:=fun i => (y i).right (m i))
      (fun i => ((y i).bounded (m i) (j i)).2) h.inv h.right

theorem scale_grows {a : ι → ℝ} {c : ℝ} (h : Tendsto (fun i => a i / m i) l (𝓝 c))
    (u : 0 < c) (t : Tendsto m l atTop) : Tendsto a l atTop := by
  apply (h.pos_mul_atTop u t).congr'
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ hi.ne'

variable {P : ι → Powers}

theorem Near.a_top (h : Near l P m) : Tendsto (fun i => ((P i).a:ℝ)) l atTop :=
  scale_grows h.a alpha_pos h.grows

theorem Near.b_top (h : Near l P m) : Tendsto (fun i => ((P i).b:ℝ)) l atTop :=
  scale_grows h.b beta_pos h.grows

theorem Near.ratio (h : Near l P m) :
    Tendsto (fun i => τ (P i).a (P i).b) l (𝓝 U) := by
  have k := h.b.div h.a alpha_pos.ne'
  rw [← U_eq,mul_div_cancel_right₀ U alpha_pos.ne'] at k
  apply k.congr'
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0)] with i t
  exact div_div_div_cancel_right₀ t.ne' _ _

end
end EPI.Mixed
