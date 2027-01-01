import EPI.CriteriaNef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp

/-! From a limit along an arbitrary growing family to a uniform threshold on a compact set. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {A X : Type*} [TopologicalSpace X] {P : A → Prop}
  {v : A → X} {R : A → ℝ} {Q : Set X}

theorem compact_threshold (hQ : IsCompact Q)
    (h : ∀ x ∈ Q, ∀ l : Filter A, Tendsto v l (𝓝 x) → Tendsto R l atTop → ∀ᶠ a in l, P a) :
    ∃ M : ℝ, ∀ a, v a ∈ Q → M ≤ R a → P a := by
  refine hQ.induction_on (p := fun S => ∃ M : ℝ, ∀ a, v a ∈ S → M ≤ R a → P a)
    ⟨0, fun _ b => b.elim⟩ ?_ ?_ ?_
  · rintro s t e ⟨m,f⟩
    exact ⟨m,fun a z => f a (e z)⟩
  · rintro s t ⟨m,f⟩ ⟨n,g⟩
    refine ⟨max m n,fun a z u => ?_⟩
    rcases z with z|z
    · exact f a z (le_trans (le_max_left ..) u)
    · exact g a z (le_trans (le_max_right ..) u)
  intro x hx
  have e := h x hx (comap v (𝓝 x) ⊓ comap R atTop)
    (tendsto_inf_left tendsto_comap) (tendsto_inf_right tendsto_comap)
  rw [Filter.eventually_iff,mem_inf_iff] at e
  obtain ⟨s,i,t,j,g⟩ := e
  obtain ⟨U,b,c⟩ := mem_comap.mp i
  obtain ⟨V,d,f⟩ := mem_comap.mp j
  obtain ⟨m,y⟩ := mem_atTop_sets.mp d
  refine ⟨U,mem_nhdsWithin_of_mem_nhds b,m,fun a u r => ?_⟩
  change a ∈ {a | P a}
  rw [g]
  exact ⟨c u,f (y _ r)⟩

variable {l : Filter A} {F G : A → ℝ} {x : ℝ}

theorem negligible (r : Tendsto R l atTop) (c : ℝ) :
    Tendsto (fun a => c / R a) l (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x:=c)).mul (tendsto_inv_atTop_zero.comp r)

theorem bounded_change (r : Tendsto R l atTop) (a : Tendsto F l (𝓝 x)) (c : ℝ)
    (h : ∀ᶠ i in l, |G i - F i| ≤ c / R i) : Tendsto G l (𝓝 x) := by
  have u : Tendsto (fun i => G i - F i) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i => -(c / R i))
      (by simpa using (negligible r c).neg) (negligible r c)
    · exact h.mono fun _ t => (abs_le.mp t).1
    · exact h.mono fun _ t => (abs_le.mp t).2
  simpa only [sub_add_cancel,zero_add] using u.add a

end
end EPI.Quartet.Asymptotic
