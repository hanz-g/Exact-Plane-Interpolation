import EPIPaperIRayInverse

/-! A smooth extension of the inverse on both normalized null loci. Only the restriction to the two loci is required to be inverse. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def separated (p q : V × ℝ) :=
  2 * F.J F.L (F.atLine p (F.project q)) +
    (F.adjust p (F.project q) + (p.2 - q.2)) * F.sq F.L

theorem separated_near (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) :
    ∀ᶠ q in 𝓝 p, F.separated p q ≠ 0 := by
  have r := F.smooth_project.continuous.continuousAt (x:=p)
  have b : ContinuousAt (F.separated p) p :=
    (continuousAt_const.mul ((F.J F.L).continuous.continuousAt.comp
      ((F.atLine_smooth p).continuous.continuousAt.comp r))).add
        ((((F.adjust_smooth h e).continuousAt.comp r).add
          (continuousAt_const.sub continuousAt_snd)).mul continuousAt_const)
  refine b.eventually_ne ?_
  rw [separated,centered,F.adjust_zero h,sub_self,add_zero,zero_mul,add_zero]
  exact mul_ne_zero two_ne_zero e

theorem remove_shift (p q : V × ℝ) :
    F.atLine p (F.project q) + (p.2-q.2) • F.L = q.1 := by
  simp only [atLine,project,line,sub_smul]
  abel

theorem back_left (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) :
    ∀ᶠ q in 𝓝 p, q ∈ F.source → F.back p (F.project q) = q := by
  filter_upwards [F.separated_near h e,
    (F.smooth_project.continuous.tendsto p).eventually (F.back_near h e)] with q o z
  intro u
  have t : F.adjust p (F.project q) = p.2 - q.2 := by
    apply F.unique (w:=F.atLine p (F.project q)) z
    · rw [remove_shift]
      exact u.2.1
    rw [F.sym _ F.L]
    exact o
  rw [back,t,remove_shift,sub_sub_cancel]

def SmoothLocal (F : Pencil V) (p : V × ℝ) : Prop :=
  ∃ G : V → V × ℝ, ContDiffAt ℝ ∞ G (F.project p) ∧
    (∀ᶠ q in 𝓝 p, q ∈ F.source → G (F.project q) = q) ∧
    ∀ᶠ y in 𝓝 (F.project p), y ∈ F.target → G y ∈ F.source ∧ F.project (G y) = y

theorem smooth_local (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) : F.SmoothLocal p := by
  refine ⟨F.back p,F.back_smooth h e,F.back_left h e,?_⟩
  filter_upwards [F.back_mem h e] with y b
  exact fun gy => ⟨b gy,F.right p y⟩

end Pencil

end
end EPI.RayPair
