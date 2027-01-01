import EPIPaperIRayTransverse

/-! Rescale a null residual against the same normalized class in the pencil. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def factor (a : ℝ) (u : V) := -F.sq (F.line a) / (2*F.J u (F.line a))

def scaled (a : ℝ) (u : V) : V × ℝ := (F.factor a u • u,a)

theorem factor_one (h : p ∈ F.source) (k : F.J p.1 (F.line p.2) ≠ 0) :
    F.factor p.2 p.1 = 1 := by
  have t := h.2.2
  rw [project,sq_add,h.2.1] at t
  rw [factor,div_eq_iff (mul_ne_zero two_ne_zero k)]
  linarith

theorem scaled_at (h : p ∈ F.source) (k : F.J p.1 (F.line p.2) ≠ 0) :
    F.scaled p.2 p.1 = p := by simp [scaled,F.factor_one h k]

theorem factor_cont (k : F.J u (F.line a) ≠ 0) : ContinuousAt (F.factor a) u := by
  unfold factor
  simp_rw [fun x => F.sym x (F.line a)]
  have o : 2*F.J (F.line a) u ≠ 0 := by rw [F.sym]; exact mul_ne_zero two_ne_zero k
  exact continuousAt_const.div
    (continuousAt_const.mul (F.J (F.line a)).continuous.continuousAt) o

theorem scaled_mem (h : F.sq u = 0) (k : F.J F.K u = 0)
    (b : F.J u (F.line a) ≠ 0) : F.scaled a u ∈ F.source := by
  refine ⟨by simp [scaled,k], by simp [scaled,sq_scale,h],?_⟩
  simp only [project,scaled,sq_add,sq_scale,h,scale_left,mul_zero,zero_add,factor]
  field_simp
  ring

def arc (p : V × ℝ) (t : ℝ) := F.scaled p.2 (F.bent p.1 t)

theorem arc_at (h : p ∈ F.source) (k : F.J p.1 (F.line p.2) ≠ 0) :
    F.arc p 0 = p := by rw [arc,F.bent_zero h.2.1,F.scaled_at h k]

end Pencil

end
end EPI.RayPair
