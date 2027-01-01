import EPIEllipticBinaryRamification

/-! A morphism preserving the valuation ring and contracting a nonzero parameter is continuous. This also applies to a ramified field embedding. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
theorem ball_continuous {F : Type*} [NormedField F] (f : F →+* F) {p : F} (j : p ≠ 0)
    (h : ‖f p‖ < 1) (b : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε v
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one v h
  have w := pow_ne_zero n j
  refine ⟨‖p^n‖,norm_pos_iff.mpr w,fun y l => ?_⟩
  rw [dist_eq_norm] at l ⊢
  have e := b ((y-x)/p^n) (by rw [norm_div];exact (div_le_one (norm_pos_iff.mpr w)).mpr l.le)
  rw [map_div₀,map_sub,map_pow,norm_div,norm_pow] at e
  exact ((div_le_one (pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr j)) n)).mp e).trans_lt k

attribute [local instance] discreteK discreteK' laurentRank
open scoped Valued
local notation "L₀" => LaurentSeries K
variable {e : ℕ} (he : e ≠ 0)
open EPI.Incidence.Coble


theorem preserves_ball {x : L₀} (h : ‖x‖ ≤ 1) : ‖ramify he x‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff,LaurentSeries.val_le_one_iff_eq_coe] at h ⊢
  obtain ⟨a,l⟩ := h
  refine ⟨stretch he a,?_⟩
  rw [← l]
  exact (ramify_apply he a).symm

theorem ramify_continuous (K : Type*) [Field K] : Continuous (ramify (K:=K) he) := by
  apply ball_continuous (p:=(parameter K).val) _ (parameter K).ne_zero _ (fun _ => preserves_ball he)
  rw [ramify_parameter,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (Valued.toNormedField.norm_lt_one_iff.mpr (v_parameter K)) he

end
end EPI.Elliptic.Binary
