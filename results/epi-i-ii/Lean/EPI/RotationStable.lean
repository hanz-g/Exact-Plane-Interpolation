import EPI.RotationChamber

/-! Choose one lift and freeze the poles before varying the slopes, the field or the three finite branch parameters. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open Filter Topology

namespace Problem

variable {r : Problem} {t : ℝ}

def lift (r : Problem) (t : ℝ) := (t+r.σ t-1)/2

def Same (r : Problem) (μ : ℤ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) :=
  ∀ i, i < r.a → P 0 i = r.P μ 0 i ∧ P 1 i = r.P μ 1 i ∧
    P 2 i = r.P μ 2 i ∧ R i = r.R μ i

def Stable (r : Problem) (μ : ℤ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ l s, r.lam < l → l < r.lam+η →
    r.σ r.base-η < s → s < r.σ r.base → r.Characters μ P R l s

theorem Narrow.nearby (w : r.Narrow) :
    ∀ᶠ t in 𝓝 r.base, r.Near t →
      r.Long (r.lift t) ∧ r.Short 0 (r.σ t) ∧ r.Short 1 (r.σ t) := by
  have h : ContinuousAt r.lift r.base := by unfold lift σ; fun_prop
  have k : ContinuousAt r.σ r.base := by unfold σ; fun_prop
  filter_upwards [h.tendsto.eventually w.long,k.tendsto.eventually (w.short 0),
    k.tendsto.eventually (w.short 1)] with t p q b y
  refine ⟨p ?_,q y.motion.1,b y.motion.1⟩
  unfold lam lift
  linarith only [y.motion.2]

variable {μ : ℤ} {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

theorem Same.transfer (u : r.Same μ P R) {l s : ℝ} (a : r.Long l) (b : r.Short μ s) :
    r.Characters μ P R l s := by
  refine ⟨a.1,a.2.1,b.1,b.2.1,fun i w => ?_⟩
  obtain ⟨h,k,j,g⟩ := u i w
  rw [h,k,j,g]
  exact (combine a b).2.2.2.2 i w

theorem Near.same (w : r.Near t) (a : r.Long (r.lift t)) (b : r.Short μ (r.σ t)) :
    r.Same μ (w.family μ).P (w.family μ).R := by
  intro i h
  obtain ⟨e,f,g,j⟩ := (combine a b).2.2.2.2 i h
  have q : (w.family μ).z i/2 = r.lift t*r.c i := by
    change ((t+r.σ t-1)*r.c i)/2 = ((t+r.σ t-1)/2)*r.c i
    ring
  change ⌊r.κ+(w.family μ).z i/2⌋ = _ ∧ ⌊-r.κ+(w.family μ).z i/2⌋ = _ ∧ _
  rw [q]
  exact ⟨e.floor,f.floor,g.floor,j.floor⟩

theorem Narrow.fixed (w : r.Narrow) :
    ∃ c : r.Choice, r.Same c.μ c.f.P c.f.R := by
  obtain ⟨η,y,k⟩ := Metric.eventually_nhds_iff.mp w.nearby
  obtain ⟨c,a,b⟩ := w.simultaneous y
  obtain ⟨l,p,q⟩ := k (y:=(c.t:ℝ)) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr a)]
    linarith only [b]) c.near
  refine ⟨c,c.near.same (μ:=c.μ) l ?_⟩
  rcases c.parity with e|e
  · rwa [e]
  rwa [e]

end Problem

end
end EPI.Moment.Rotation
