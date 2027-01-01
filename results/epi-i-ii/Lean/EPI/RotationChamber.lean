import EPI.RotationWall

/-! Independently varying the two slopes preserves all four integer arrays in one quadrant next to the nominal pair. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open Filter Topology

namespace Problem

variable {r : Problem} {t : ℝ}

def Long (r : Problem) (l : ℝ) := 0 < l ∧ l < 1 ∧ ∀ i, i < r.a →
    Strict (r.κ+l*r.c i) (r.P 0 0 i) ∧ Strict (-r.κ+l*r.c i) (r.P 0 1 i)

def Short (r : Problem) (μ : ℤ) (s : ℝ) := 0 < s ∧ s < 1 ∧ ∀ i, i < r.a →
    Strict ((9-(μ:ℝ))*r.n/2+(1-s)*r.c i) (r.P μ 2 i) ∧
    Strict ((μ:ℝ)*r.n/2-s*r.c i) (r.R μ i)

theorem combine {l s : ℝ} {μ : ℤ} (h : r.Long l) (g : r.Short μ s) :
    r.Characters μ (r.P μ) (r.R μ) l s := by
  refine ⟨h.1,h.2.1,g.1,g.2.1,fun i w => ?_⟩
  exact ⟨(h.2.2 i w).1,(h.2.2 i w).2,g.2.2 i w⟩

theorem Narrow.long (w : r.Narrow) :
    ∀ᶠ l in 𝓝 r.lam, r.lam < l → r.Long l := by
  have e : ∀ᶠ l in 𝓝 r.lam, ∀ i : Fin r.a, r.lam < l →
      Strict (r.κ+l*r.c i) (r.P 0 0 i) ∧ Strict (-r.κ+l*r.c i) (r.P 0 1 i) := by
    apply eventually_all.mpr
    intro i
    have t : Tendsto (fun l => l-r.lam) (𝓝 r.lam) (𝓝 0) := by
      have u : ContinuousAt (fun l => l-r.lam) r.lam := by fun_prop
      simpa only [sub_self] using u.tendsto
    filter_upwards [t.eventually (strict_wall (r.κ+r.lam*r.c i) (w.moving i)),
      t.eventually (strict_wall (-r.κ+r.lam*r.c i) (w.moving i))] with l a b h
    have y := sub_pos.mpr h
    constructor
    · convert a y using 1 <;> first | rfl | ring
    convert b y using 1 <;> first | rfl | ring
  filter_upwards [e,gt_mem_nhds w.interior.2.1] with l a b h
  exact ⟨w.interior.1.trans h,b,fun i v => a ⟨i,v⟩ h⟩

theorem Narrow.short (w : r.Narrow) (μ : ℤ) :
    ∀ᶠ s in 𝓝 (r.σ r.base), s < r.σ r.base → r.Short μ s := by
  have e : ∀ᶠ s in 𝓝 (r.σ r.base), ∀ i : Fin r.a, s < r.σ r.base →
      Strict ((9-(μ:ℝ))*r.n/2+(1-s)*r.c i) (r.P μ 2 i) ∧
      Strict ((μ:ℝ)*r.n/2-s*r.c i) (r.R μ i) := by
    apply eventually_all.mpr
    intro i
    have t : Tendsto (fun s => r.σ r.base-s) (𝓝 (r.σ r.base)) (𝓝 0) := by
      have u : ContinuousAt (fun s => r.σ r.base-s) (r.σ r.base) := by fun_prop
      simpa only [sub_self] using u.tendsto
    filter_upwards [t.eventually (strict_wall ((9-(μ:ℝ))*r.n/2+(1-r.σ r.base)*r.c i) (w.moving i)),
      t.eventually (strict_wall ((μ:ℝ)*r.n/2-r.σ r.base*r.c i) (w.moving i))] with s a b h
    have y := sub_pos.mpr h
    constructor
    · convert a y using 1 <;> first | rfl | ring
    convert b y using 1 <;> first | rfl | ring
  filter_upwards [e,lt_mem_nhds w.interior.2.2.1] with s a b h
  exact ⟨b,h.trans w.interior.2.2.2,fun i v => a ⟨i,v⟩ h⟩

end Problem

end
end EPI.Moment.Rotation
