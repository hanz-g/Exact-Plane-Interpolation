import EPIPaperIRayChange

/-! The inverse chart stays in the admissible sector on a relative neighbourhood. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

theorem good_near (h : R.Good x) : ∀ᶠ y in 𝓝 x, R.Good y := by
  have j (w : V) : Continuous (fun y : V × ℝ => R.J y.1 w) :=
    (R.J.continuous.comp continuous_fst).clm_apply continuous_const
  have q : Continuous (fun y : V × ℝ => R.pencil.sq (R.Y y.2)) :=
    R.pencil.smooth_sq.continuous.comp (R.y_smooth.continuous.comp continuous_snd)
  filter_upwards [continuousAt_const.eventually_lt continuousAt_snd h.ratio,
    continuousAt_const.eventually_lt (j R.C).continuousAt h.slow,
    continuousAt_const.eventually_lt (j R.B).continuousAt h.fast,
    q.continuousAt.eventually_lt continuousAt_const h.neg] with y a b c d
  exact ⟨a,b,c,d⟩

theorem forward_smooth (h : R.Good x) : ContDiffAt ℝ ∞ R.forward x := by
  have b := R.pencil.smooth_project.contDiffAt.comp x (R.enter_smooth h)
  apply b.congr_of_eventuallyEq
  filter_upwards [R.good_near h] with y g
  exact R.enter_eq g |>.symm

theorem enter_pos (h : R.Good x) : 0 < (R.enter x).2 := inv_pos.mpr (R.rate_pos h.ratio)

theorem leave_smooth_at (h : R.Good x) : ContDiffAt ℝ ∞ R.leave (R.enter x) :=
  R.leave_smooth (R.enter_pos h).ne' (R.enter_c h).ne'

theorem right_near (h : R.Valid x) :
    ∀ᶠ q in 𝓝 (R.enter x), q ∈ R.pencil.source →
      R.leave q ∈ R.sectionSet ∧ R.enter (R.leave q) = q ∧
        R.forward (R.leave q) = R.pencil.project q := by
  have d := (R.enter_pos h.toGood).ne'
  have b := (R.unpack_smooth d).continuousAt.eventually (R.good_near (R.unpack_enter h))
  filter_upwards [continuousAt_snd.eventually_ne d,b] with q n g
  intro z
  have m := R.leave_mem z g
  have j := R.chart_right z n g
  refine ⟨m,j,?_⟩
  rw [← R.enter_eq m.1.toGood,j]

theorem leave_limit (h : x ∈ R.sectionSet) : Tendsto R.leave (𝓝 (R.enter x)) (𝓝 x) := by
  have a := (R.leave_smooth_at h.1.toGood).continuousAt.tendsto
  rwa [R.chart_left h] at a

end Pair

end
end EPI.RayPair
