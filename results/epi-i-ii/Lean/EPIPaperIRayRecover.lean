import EPIPaperIRayNormalize

/-! Recover the residual and ratio from a numerical solution near an admissible pair. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

def unpack (p : V × ℝ) := (p.1,R.ratio p.2)

theorem unpack_valid (h : p ∈ R.pencil.source) (g : R.Good (R.unpack p)) :
    R.Valid (R.unpack p) := ⟨g,h.1,h.2.1⟩

theorem recovered_coeff (h : p ∈ R.pencil.source) (d : p.2 ≠ 0)
    (g : R.Good (R.unpack p)) : R.coeff p.1 (R.ratio p.2) = p.2 := by
  have e := h.2.2
  rw [Pencil.project,R.ratio_line d,R.pencil.sq_step,h.2.1,zero_add] at e
  change 2*p.2*R.J p.1 (R.Y (R.ratio p.2)) + _ = 0 at e
  have z : R.pencil.sq (R.Y (R.ratio p.2)) ≠ 0 := g.neg.ne
  rw [coeff,div_eq_iff z]
  apply mul_left_cancel₀ d
  linear_combination -e

theorem chart_right (h : p ∈ R.pencil.source) (d : p.2 ≠ 0)
    (g : R.Good (R.unpack p)) : R.enter (R.leave p) = p := by
  have c := R.enter_scale (R.unpack p) (inv_pos.mpr g.slow)
  change R.enter (R.leave p) = R.enter (R.unpack p) at c
  rw [c]
  simp only [enter,unpack,size,R.rate_ratio d,R.recovered_coeff h d g,
    mul_inv_cancel₀ d,inv_one,one_smul,inv_inv,Prod.mk.eta]

theorem leave_mem (h : p ∈ R.pencil.source) (g : R.Good (R.unpack p)) :
    R.leave p ∈ R.sectionSet := R.section_of_valid (R.unpack_valid h g)

theorem unpack_enter (h : R.Valid x) : R.Good (R.unpack (R.enter x)) := by
  simp only [unpack,enter,R.ratio_rate (R.rate_pos h.ratio).ne']
  exact (R.valid_scale h (inv_pos.mpr (R.size_pos h.toGood))).toGood

theorem enter_dot (h : R.Valid x) :
    0 < R.pencil.J (R.enter x).1 (R.pencil.line (R.enter x).2) := by
  have v := R.y_dot (R.unpack_enter h)
  have z : 0 < (R.enter x).2 := inv_pos.mpr (R.rate_pos h.ratio)
  rw [R.ratio_line z.ne',map_smul,smul_eq_mul]
  exact mul_pos z v

theorem enter_criterion (h : R.Good x) :
    R.pencil.J R.pencil.L (R.enter x).1 ≠ 0 ↔
    R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0 := by
  rw [← R.crit]
  change R.J R.L ((R.size x.1 x.2)⁻¹ • x.1) ≠ 0 ↔ _
  rw [map_smul,smul_eq_mul,mul_ne_zero_iff]
  simp [(R.size_pos h).ne']

end Pair

end
end EPI.RayPair
