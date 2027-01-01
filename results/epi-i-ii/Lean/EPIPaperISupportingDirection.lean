import EPIPaperIDirectionalNefCone

/-! I, Corollary 9.5. If a linear functional attains a local positive
maximum on the unit sphere, its vector is parallel to the maximizer.
One perturbation along that vector suffices, without differentiation. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w y : ι → ℝ} {U : Set (ι → ℝ)}

theorem unit_perturbation (h : sphereOpen U) (a : w ∈ U) (y : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ 0 < radius (w + t • y) ∧ unitOrder (w + t • y) ∈ U := by
  obtain ⟨V,o,e⟩ := h.2
  rw [e] at a ⊢
  have hw : radius w = 1 := a.1
  have s : Tendsto (fun t : ℝ => w + t • y) (𝓝[>] 0) (𝓝 w) := by
    have cont : Continuous (fun t : ℝ => w + t • y) := by fun_prop
    have r : Tendsto (fun t : ℝ => w + t • y) (𝓝[>] 0) (𝓝 (w + (0:ℝ) • y)) :=
      cont.continuousWithinAt
    rwa [zero_smul,add_zero] at r
  have r := (continuous_radius.tendsto _).comp s
  have t : Tendsto (fun t : ℝ => unitOrder (w + t • y)) (𝓝[>] 0) (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have j := (tendsto_pi_nhds.mp s i).div r (by rw [hw];norm_num)
    rw [hw,div_one] at j
    exact j
  have b := (t.eventually_mem (o.mem_nhds a.2)).and
    (r.eventually (lt_mem_nhds (show 0 < radius w by rw [hw];norm_num)))
  obtain ⟨x,⟨m,l⟩,z⟩ := (b.and (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  exact ⟨x,z,l,unit_order_norm _ l,m⟩

theorem supporting (h : sphereOpen U) (a : w ∈ U) {D : ℝ} (hd : 0 < D)
    (e : ∑ i, w i * y i = D)
    (f : ∀ x ∈ U, (∑ i, x i * y i) ≤ D) : y = D • w := by
  have hw : radius w = 1 := (h.1 a).2
  obtain ⟨t,z,r,m⟩ := unit_perturbation h a y
  have q := f _ m
  simp only [unitOrder,div_mul_eq_mul_div,← Finset.sum_div] at q
  rw [div_le_iff₀ r] at q
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
    e,← Finset.mul_sum,← sq,← radius_sq] at q
  have g := radius_triangle w (t • y)
  rw [hw,radius_smul,abs_of_pos z] at g
  have bnd : radius y ≤ D := by
    by_contra! l
    have k := q.trans (mul_le_mul_of_nonneg_left g hd.le)
    linarith only [k,mul_pos (mul_pos z (hd.trans l)) (sub_pos.mpr l)]
  by_contra! ha
  have b : 0 < radius (y-D • w) ^ 2 := sq_pos_of_pos (chord_positive ha)
  have j : (∑ i, y i * ((-D) • w) i) = -D * D := by
    rw [← e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_comm (y i),mul_assoc]
  rw [sub_eq_add_neg,← neg_smul,radius_add_sq,j,radius_smul,mul_pow,sq_abs,neg_sq,hw] at b
  linarith only [b,pow_le_pow_left₀ (radius_nonneg y) bnd 2]

end
end EPI.Directional
