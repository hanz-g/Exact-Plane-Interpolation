import EPI.AsymptoticBound

/-! Compact families, bounded perturbations and normalization in the nonnegative degree-one slice. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {A D K I J : Type*} [Field K] {l : Filter A}
  {n : A → J → ℕ} {q : A → I → Cluster K} {x : Input J I} {R : A → ℝ}

theorem plain_limit
    (a : Tendsto (fun i => ray (R i) (totalWeight (n i) (q i))) l (𝓝 x))
    (b : Tendsto R l atTop) :
    Tendsto (fun i => ray (R i) (vector (n i) (plain (q i)))) l (𝓝 (transform x)) := by
  have h := continuous_transform.continuousAt.tendsto.comp a
  apply tendsto_pi_nhds.mpr
  intro j
  exact bounded_change b (tendsto_pi_nhds.mp h j) 1
    ((b.eventually (eventually_gt_atTop 0)).mono fun i e => transform_error _ _ e j)

theorem perturbed {p t : A → D → ℕ} {z : D → ℝ}
    (a : Tendsto (fun i => ray (R i) (p i)) l (𝓝 z))
    (b : Tendsto R l atTop) {c : ℕ} (h : ∀ i, close (p i) (t i) c) :
    Tendsto (fun i => ray (R i) (t i)) l (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact bounded_change b (tendsto_pi_nhds.mp a j) (c:ℝ)
    ((b.eventually (eventually_gt_atTop 0)).mono fun i e => close_error (h i) e j)

theorem eventually_each {B : A → Type*} (d : ∀ i, B i) {P : (i : A) → B i → Prop}
    (h : ∀ y : ∀ i, B i, ∀ᶠ i in l, P i (y i)) : ∀ᶠ i in l, ∀ y, P i y := by
  classical
  have aux (i : A) : ∃ y, P i y → ∀ z, P i z := by
    by_cases e : ∀ z, P i z
    · exact ⟨d i, fun _ => e⟩
    push Not at e
    obtain ⟨z,f⟩ := e
    exact ⟨z,fun u => (f u).elim⟩
  choose y e using aux
  exact (h y).mono e

theorem norm_limit [Fintype D] {y : A → D → ℝ} {z : D → ℝ}
    (a : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => countSq (y i)) l (𝓝 (countSq z)) :=
  tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp a i).pow 2

def slice (D : Type*) [Fintype D] := {x : D → ℝ | countSq x = 1 ∧ ∀ i, 0 ≤ x i}

theorem unit_limit [Fintype D] {p : A → D → ℕ} {z : D → ℝ}
    (a : Tendsto (fun i => ray (R i) (p i)) l (𝓝 z)) (b : Tendsto R l atTop)
    (u : countSq z = 1) :
    Tendsto (fun i => unit (p i)) l (𝓝[slice D] z) := by
  have r : Tendsto (fun i => radius (p i) / R i) l (𝓝 1) := by
    have e := (norm_limit a).sqrt
    rw [u,Real.sqrt_one] at e
    apply e.congr'
    filter_upwards [b.eventually (eventually_gt_atTop 0)] with i t
    rw [ray_square,Real.sqrt_div (by positivity),Real.sqrt_sq t.le,radius]
  have s : ∀ᶠ i in l, 0 < radius (p i) := by
    filter_upwards [r.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      b.eventually (eventually_gt_atTop 0)] with i e t
    exact (lt_div_iff₀ t).mp e |>.trans_le' (by simp)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    have e := (tendsto_pi_nhds.mp a i).div r (by norm_num)
    rw [div_one] at e
    apply e.congr'
    filter_upwards [b.eventually (eventually_gt_atTop 0)] with k t
    simp [ray,unit,div_div_div_cancel_right₀ t.ne']
  · filter_upwards [s] with i t
    exact ⟨unit_square _ t,fun j => div_nonneg (Nat.cast_nonneg _) t.le⟩

end
end EPI.Quartet.Asymptotic
