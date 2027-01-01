import EPI.RotationRank

/-! Rational perturbations in one variable. A continuous nonconstant displacement near an integral endpoint leaves that endpoint without reaching another integer. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

open Filter Topology

theorem strict_near {x : ℝ} {f : ℝ → ℝ} (h : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, f y ≠ f x → 0 < Int.fract (f y) := by
  have r := tendsto_order.mp h.tendsto
  have u := r.2 ((⌊f x⌋:ℝ)+1) (Int.lt_floor_add_one _)
  rcases (Int.floor_le (f x)).eq_or_lt with z|z
  · have g := r.1 ((⌊f x⌋:ℝ)-1) (by linarith)
    filter_upwards [g,u] with y a b
    intro e
    apply Int.fract_pos.mpr
    intro p
    have t : ⌊f x⌋-1 < ⌊f y⌋ := by
      have f' : (↑(⌊f x⌋-1:ℤ):ℝ) < ⌊f y⌋ := by push_cast; linarith
      exact_mod_cast f'
    have q : ⌊f y⌋ < ⌊f x⌋+1 := by rw [Int.floor_lt];push_cast;exact b
    exact e (p.trans ((by rw [show ⌊f y⌋=⌊f x⌋ by omega]; exact z)))
  have g := r.1 _ z
  filter_upwards [g,u] with y a b
  intro _
  apply Int.fract_pos.mpr
  rw [Int.floor_eq_iff.mpr ⟨a.le,b⟩]
  exact a.ne'

theorem rat_after {x ε : ℝ} {p : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, p y) (e : 0 < ε) :
    ∃ q : ℚ, x < (q:ℝ) ∧ (q:ℝ) < x+ε ∧ p q := by
  obtain ⟨δ,w,g⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨q,l,r⟩ := exists_rat_btwn (show x < min (x+ε) (x+δ) by simp [e,w])
  have y := lt_min_iff.mp r
  exact ⟨q,l,y.1,g (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]; linarith only [y.2])⟩

end
end EPI.Moment.Rotation
