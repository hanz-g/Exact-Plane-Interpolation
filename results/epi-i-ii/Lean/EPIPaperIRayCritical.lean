import EPIPaperIRayReflection

/-! At a critical pair even local injectivity fails. The witnesses can be placed in any prescribed open sector. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def OneToOne (p : V × ℝ) := ∃ s ∈ 𝓝 p, Set.InjOn F.project (F.source ∩ s)

theorem injective_of_local (i : F.SmoothLocal p) : F.OneToOne p := by
  obtain ⟨g,_,l,_⟩ := i
  refine ⟨{q | q ∈ F.source → g (F.project q) = q},l,?_⟩
  rintro q ⟨v,h⟩ w ⟨y,k⟩ e
  exact (h v).symm.trans ((congrArg g e).trans (k y))

theorem whole_line (h : p ∈ F.source) (e : F.J F.L p.1 = 0) (r : F.sq F.L = 0) :
    ∀ t, F.slide p t ∈ F.source := by
  intro t
  rw [F.slide_mem h,e,r]
  ring

theorem critical_line (h : p ∈ F.source) (e : F.J F.L p.1 = 0)
    (r : F.sq F.L = 0) : ¬ F.OneToOne p := by
  rintro ⟨s,d,j⟩
  have c : Continuous (F.slide p) :=
    (F.path_cont p.1).prodMk (continuous_const.sub continuous_id)
  have lim := c.tendsto 0
  rw [F.slide_zero] at lim
  have z : ∀ᶠ t in 𝓝[≠] (0:ℝ), F.slide p t ∈ s :=
    (lim.mono_left nhdsWithin_le_nhds) d
  obtain ⟨t,b,u⟩ := (z.and (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin)).exists
  exact u ((F.slide_eq p).mp (j ⟨F.whole_line h e r t,b⟩
    ⟨h,mem_of_mem_nhds d⟩ (F.slide_project p t)))

theorem critical_fold (h : p ∈ F.source) (e : F.J F.L p.1 = 0)
    (k : F.J p.1 (F.line p.2) ≠ 0) (r : F.sq F.L ≠ 0) : ¬ F.OneToOne p := by
  rintro ⟨s,d,j⟩
  have c := (F.arc_limit h e k).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have m := (F.reflection_cont.tendsto p).comp c
  rw [(F.fixed_iff r p).mpr e] at m
  have z : ∀ᶠ t in 𝓝[≠] (0:ℝ), F.arc p t ∈ s ∧ F.reflected (F.arc p t) ∈ s :=
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), F.arc p t ∈ s from c d).and (m d)
  obtain ⟨t,⟨b,u⟩,a,x⟩ := (z.and (F.arc_regular h e k r)).exists
  exact x ((F.fixed_iff r _).mp (j ⟨F.other_mem a r,u⟩ ⟨a,b⟩ (F.slide_project _ _)))

theorem critical (h : p ∈ F.source) (e : F.J F.L p.1 = 0)
    (k : F.J p.1 (F.line p.2) ≠ 0) : ¬ F.OneToOne p := by
  by_cases r : F.sq F.L = 0
  · exact F.critical_line h e r
  exact F.critical_fold h e k r

end Pencil

end
end EPI.RayPair
