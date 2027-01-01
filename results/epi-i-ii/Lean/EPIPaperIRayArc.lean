import EPIPaperIRayRescale

/-! A critical normalized pair with nonisotropic direction is a limit of noncritical pairs with the same ratio. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

theorem bent_limit (h : p ∈ F.source) (e : F.J F.L p.1 = 0)
    (k : F.J p.1 (F.line p.2) ≠ 0) : Tendsto (F.bent p.1) (𝓝 0) (𝓝 p.1) := by
  have z : F.J F.auxDir p.1 ≠ 0 := by rw [F.u_aux h e];exact k
  simpa only [F.bent_zero h.2.1] using (F.bent_cont h.2.1 z).tendsto

theorem arc_limit (h : p ∈ F.source) (e : F.J F.L p.1 = 0)
    (k : F.J p.1 (F.line p.2) ≠ 0) : Tendsto (F.arc p) (𝓝 0) (𝓝 p) := by
  have c : ContinuousAt (F.scaled p.2) p.1 :=
    ((F.factor_cont k).smul continuousAt_id).prodMk_nhds continuousAt_const
  have b := c.tendsto.comp (F.bent_limit h e k)
  rw [F.scaled_at h k] at b
  exact b

theorem arc_regular (h : p ∈ F.source) (e : F.J F.L p.1 = 0)
    (k : F.J p.1 (F.line p.2) ≠ 0) (r : F.sq F.L ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), F.arc p t ∈ F.source ∧ F.J F.L (F.arc p t).1 ≠ 0 := by
  have z : F.J F.auxDir p.1 ≠ 0 := by rw [F.u_aux h e];exact k
  have d : F.J (F.line p.2) p.1 ≠ 0 := by rw [F.sym];exact k
  have b := F.bent_limit h e k
  have l := b.eventually ((F.J (F.line p.2)).continuous.continuousAt.eventually_ne d)
  have o := b.eventually ((F.factor_cont k).eventually_ne
    (show F.factor p.2 p.1 ≠ 0 by rw [F.factor_one h k];exact one_ne_zero))
  filter_upwards [self_mem_nhdsWithin, (F.bent_null h.2.1 z).filter_mono nhdsWithin_le_nhds,
    l.filter_mono nhdsWithin_le_nhds,o.filter_mono nhdsWithin_le_nhds] with t ht i j g
  refine ⟨F.scaled_mem i (F.bent_perp h.1 t) ?_,?_⟩
  · rw [F.sym]
    exact j
  change F.J F.L (F.factor p.2 (F.bent p.1 t) • F.bent p.1 t) ≠ 0
  rw [map_smul,smul_eq_mul,F.bent_dot r e]
  exact mul_ne_zero g (mul_ne_zero ht r)

end Pencil

end
end EPI.RayPair
