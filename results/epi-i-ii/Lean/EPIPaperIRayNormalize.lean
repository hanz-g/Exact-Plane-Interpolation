import EPIPaperIRayPositive

/-! The actual positive ray map is the affine projection in normalized coordinates. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

def enter (x : V × ℝ) : V × ℝ :=
  ((R.size x.1 x.2)⁻¹ • x.1,(R.rate x.2)⁻¹)

def leave (p : V × ℝ) : V × ℝ :=
  ((R.J p.1 R.C)⁻¹ • p.1,R.ratio p.2)

def forward (x : V × ℝ) := (R.size x.1 x.2)⁻¹ • R.raw x.1 x.2

theorem enter_scale (x : V × ℝ) {c : ℝ} (e : 0 < c) :
    R.enter (c • x.1,x.2) = R.enter x := by
  simp only [enter,size_scale,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ e.ne',mul_one]

theorem forward_scale (x : V × ℝ) {c : ℝ} (e : 0 < c) :
    R.forward (c • x.1,x.2) = R.forward x := by
  simp only [forward,size_scale,raw_scale,smul_smul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ e.ne',mul_one]

theorem enter_eq (h : R.Good x) :
    R.pencil.project (R.enter x) = R.forward x := by
  have e := (R.rate_pos h.ratio).ne'
  have z : (R.size x.1 x.2)⁻¹ * R.coeff x.1 x.2 = (R.rate x.2)⁻¹ := by
    rw [size,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (R.coeff_pos h).ne',mul_one]
  simp only [Pencil.project,enter,R.line_eq e,forward,raw,smul_add,smul_smul,z]

theorem enter_mem (h : R.Valid x) : R.enter x ∈ R.pencil.source := by
  refine ⟨?_,?_,?_⟩
  · change R.J R.K ((R.size x.1 x.2)⁻¹ • x.1) = 0
    rw [map_smul,h.perp,smul_zero]
  · simp only [enter,R.pencil.sq_scale,h.isotropic,mul_zero]
  rw [R.enter_eq h.toGood,forward,R.pencil.sq_scale,R.raw_null h,mul_zero]

theorem forward_mem (h : R.Valid x) : R.forward x ∈ R.pencil.target := by
  rw [← R.enter_eq h.toGood]
  exact R.pencil.maps (R.enter_mem h)

theorem enter_c (h : R.Good x) : 0 < R.J (R.enter x).1 R.C := by
  change 0 < R.J ((R.size x.1 x.2)⁻¹ • x.1) R.C
  rw [R.sym,map_smul,smul_eq_mul,R.sym R.C]
  exact mul_pos (inv_pos.mpr (R.size_pos h)) h.slow

theorem leave_enter (h : R.Good x) : R.leave (R.enter x) = R.ray x := by
  have a := R.ray_identical x (inv_pos.mpr (R.size_pos h))
  simp only [leave,enter,R.ratio_rate (R.rate_pos h.ratio).ne']
  exact a

theorem chart_left (h : x ∈ R.sectionSet) : R.leave (R.enter x) = x := by
  rw [R.leave_enter h.1.toGood]
  simp [ray,h.2]

end Pair

end
end EPI.RayPair
