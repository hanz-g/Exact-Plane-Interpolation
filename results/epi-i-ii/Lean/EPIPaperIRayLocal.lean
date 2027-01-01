import EPIPaperIRayOpenness

/-! Smooth local inverse on rays with the actual UC = 1 and KD = 1 sections. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

def SmoothLocal (x : V × ℝ) : Prop :=
  ∃ G : V → V × ℝ, ContDiffAt ℝ ∞ G (R.forward x) ∧
    (∀ᶠ q in 𝓝 x, q ∈ R.sectionSet → G (R.forward q) = q) ∧
    ∀ᶠ y in 𝓝 (R.forward x), y ∈ R.pencil.target →
      G y ∈ R.sectionSet ∧ R.forward (G y) = y

def OneToOne (x : V × ℝ) : Prop :=
  ∃ s ∈ 𝓝 x, Set.InjOn R.forward (R.sectionSet ∩ s)

theorem pass_inverse (h : x ∈ R.sectionSet) (i : R.pencil.SmoothLocal (R.enter x)) :
    R.SmoothLocal x := by
  obtain ⟨G,b,l,r⟩ := i
  have c : G (R.pencil.project (R.enter x)) = R.enter x :=
    l.self_of_nhds (R.enter_mem h.1)
  have t := b.continuousAt.tendsto
  rw [c] at t
  have v : ContDiffAt ℝ ∞ R.leave (G (R.pencil.project (R.enter x))) := by
    rw [c]
    exact R.leave_smooth_at h.1.toGood
  refine ⟨R.leave ∘ G,?_,?_,?_⟩
  · rw [← R.enter_eq h.1.toGood]
    exact v.comp _ b
  · filter_upwards [(R.enter_smooth h.1.toGood).continuousAt.eventually l] with q a
    intro g
    rw [Function.comp_apply,← R.enter_eq g.1.toGood,a (R.enter_mem g.1),R.chart_left g]
  rw [← R.enter_eq h.1.toGood]
  filter_upwards [r,t.eventually (R.right_near h.1)] with y f j
  intro e
  obtain ⟨w,o⟩ := f e
  exact ⟨(j w).1,(j w).2.2.trans o⟩

theorem injective_of_local (i : R.SmoothLocal x) : R.OneToOne x := by
  obtain ⟨g,_,l,_⟩ := i
  refine ⟨{q | q ∈ R.sectionSet → g (R.forward q) = q},l,?_⟩
  rintro q ⟨v,h⟩ w ⟨y,k⟩ e
  exact (h v).symm.trans ((congrArg g e).trans (k y))

theorem pass_injective (h : x ∈ R.sectionSet) (i : R.OneToOne x) :
    R.pencil.OneToOne (R.enter x) := by
  obtain ⟨s,w,j⟩ := i
  have c : ∀ᶠ p in 𝓝 (R.enter x), R.leave p ∈ s := (R.leave_limit h) w
  let b := (R.right_near h.1).and c
  refine ⟨_,b,?_⟩
  rintro p ⟨g,k⟩ q ⟨f,l⟩ e
  obtain ⟨a,d,t⟩ := k.1 g
  obtain ⟨z,u,m⟩ := l.1 f
  have v := j ⟨a,k.2⟩ ⟨z,l.2⟩ (t.trans (e.trans m.symm))
  exact d.symm.trans ((congrArg R.enter v).trans u)

end Pair

end
end EPI.RayPair
