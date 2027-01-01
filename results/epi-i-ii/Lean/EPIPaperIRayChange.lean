import EPIPaperIRayRecover

/-! Both changes of coordinates extend smoothly off the constrained loci. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

theorem y_smooth : ContDiff ℝ ∞ R.Y :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem rate_smooth : ContDiff ℝ ∞ R.rate :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem ratio_smooth (d : a ≠ 0) : ContDiffAt ℝ ∞ R.ratio a :=
  (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
    (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero R.κpos.ne' d)

theorem size_smooth (h : R.Good x) :
    ContDiffAt ℝ ∞ (fun y : V × ℝ => R.size y.1 y.2) x := by
  have v : ContDiff ℝ ∞ (fun y : V × ℝ => R.Y y.2) := R.y_smooth.comp contDiff_snd
  have b : ContDiff ℝ ∞ (fun y : V × ℝ => R.J y.1 (R.Y y.2)) :=
    (R.J.contDiff.comp contDiff_fst).clm_apply v
  exact ((contDiffAt_const.mul b.contDiffAt).div
    (R.pencil.smooth_sq.comp v).contDiffAt h.neg.ne).mul
    (R.rate_smooth.comp contDiff_snd).contDiffAt

theorem enter_smooth (h : R.Good x) : ContDiffAt ℝ ∞ R.enter x :=
  (((R.size_smooth h).inv (R.size_pos h).ne').smul contDiffAt_fst).prodMk
    ((R.rate_smooth.comp contDiff_snd).contDiffAt.inv (R.rate_pos h.ratio).ne')

theorem leave_smooth (d : p.2 ≠ 0) (b : R.J p.1 R.C ≠ 0) :
    ContDiffAt ℝ ∞ R.leave p := by
  have v : ContDiff ℝ ∞ (fun y : V × ℝ => R.J y.1 R.C) :=
    (R.J.contDiff.comp contDiff_fst).clm_apply contDiff_const
  exact ((v.contDiffAt.inv b).smul contDiffAt_fst).prodMk
    ((R.ratio_smooth d).comp _ contDiffAt_snd)

theorem unpack_smooth (d : p.2 ≠ 0) : ContDiffAt ℝ ∞ R.unpack p :=
  contDiffAt_fst.prodMk ((R.ratio_smooth d).comp _ contDiffAt_snd)

end Pair

end
end EPI.RayPair
