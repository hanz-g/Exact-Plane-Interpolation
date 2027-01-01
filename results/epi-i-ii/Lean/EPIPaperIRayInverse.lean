import EPIPaperIRayCorrection

/-! The normalized inverse takes target solutions to source solutions and projects back identically. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def atLine (p : V × ℝ) (y : V) := y - F.line p.2

def adjust (p : V × ℝ) (y : V) := F.delta p.1 (F.atLine p y)

def back (p : V × ℝ) (y : V) : V × ℝ :=
  (F.atLine p y + F.adjust p y • F.L, p.2 - F.adjust p y)

theorem centered (p : V × ℝ) : F.atLine p (F.project p) = p.1 := by
  rw [atLine,project,add_sub_cancel_right]

theorem adjust_zero (h : p ∈ F.source) : F.adjust p (F.project p) = 0 := by
  rw [adjust,centered,F.delta_at h.2.1]

theorem right (p : V × ℝ) (y : V) : F.project (F.back p y) = y := by
  simp only [project,back,atLine,line,sub_smul]
  abel

theorem atLine_smooth (p : V × ℝ) : ContDiff ℝ ∞ (F.atLine p) :=
  contDiff_id.sub contDiff_const

theorem adjust_smooth (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (F.adjust p) (F.project p) := by
  have d : ContDiffAt ℝ ∞ (F.delta p.1) (F.atLine p (F.project p)) := by
    rw [centered]
    exact F.smooth_delta h.2.1 e
  exact d.comp _ (F.atLine_smooth p).contDiffAt

theorem back_smooth (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (F.back p) (F.project p) := by
  have a := F.adjust_smooth h e
  exact ((F.atLine_smooth p).contDiffAt.add (a.smul contDiffAt_const)).prodMk
    (contDiffAt_const.sub a)

theorem back_near (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) :
    ∀ᶠ y in 𝓝 (F.project p), F.sq (F.back p y).1 = 0 := by
  have a : Tendsto (F.atLine p) (𝓝 (F.project p)) (𝓝 p.1) := by
    simpa only [centered] using (F.atLine_smooth p).continuous.tendsto (F.project p)
  exact a.eventually (F.correct_near h.2.1 e)

theorem back_mem (h : p ∈ F.source) (e : F.J F.L p.1 ≠ 0) :
    ∀ᶠ y in 𝓝 (F.project p), y ∈ F.target → F.back p y ∈ F.source := by
  filter_upwards [F.back_near h e] with y g
  intro t
  refine ⟨?_,g,by rw [right];exact t.2⟩
  change F.J F.K (F.atLine p y + _ • F.L) = 0
  rw [map_add,map_smul,F.perp,smul_zero,add_zero,atLine,map_sub,k_line,t.1,sub_self]

end Pencil

end
end EPI.RayPair
