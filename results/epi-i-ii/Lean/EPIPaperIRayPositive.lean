import EPIPaperIRayParameter

/-! Positive representatives of future rays. Other strict sign tests may be imposed by further open restriction. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

structure Good (x : V × ℝ) : Prop where
  ratio : 0 < x.2
  slow : 0 < R.J x.1 R.C
  fast : 0 < R.J x.1 R.B
  neg : R.pencil.sq (R.Y x.2) < 0

structure Valid (x : V × ℝ) : Prop extends R.Good x where
  perp : R.J R.K x.1 = 0
  isotropic : R.pencil.sq x.1 = 0

def sectionSet : Set (V × ℝ) := {x | R.Valid x ∧ R.J x.1 R.C = 1}

theorem y_dot (h : R.Good x) : 0 < R.J x.1 (R.Y x.2) := by
  rw [Y,map_add,map_smul,smul_eq_mul]
  exact add_pos h.slow (mul_pos h.ratio h.fast)

theorem coeff_pos (h : R.Good x) : 0 < R.coeff x.1 x.2 :=
  div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (R.y_dot h)) h.neg

theorem size_pos (h : R.Good x) : 0 < R.size x.1 x.2 :=
  mul_pos (R.coeff_pos h) (R.rate_pos h.ratio)

theorem raw_null (h : R.Valid x) : R.pencil.sq (R.raw x.1 x.2) = 0 := by
  rw [raw,R.pencil.sq_step,h.isotropic,zero_add,coeff]
  have b := h.neg.ne
  change 2 * _ * R.J x.1 _ + _ = _
  field_simp
  ring

theorem valid_scale (h : R.Valid x) {c : ℝ} (e : 0 < c) :
    R.Valid (c • x.1,x.2) := by
  have z (v : V) : R.J (c • x.1) v = c * R.J x.1 v := R.pencil.scale_left _ _ _
  exact ⟨⟨h.ratio,by rw [z]; exact mul_pos e h.slow,by rw [z]; exact mul_pos e h.fast,
    h.neg⟩,by simp only [map_smul,h.perp,smul_zero],
    by rw [R.pencil.sq_scale,h.isotropic,mul_zero]⟩

def ray (x : V × ℝ) : V × ℝ := ((R.J x.1 R.C)⁻¹ • x.1,x.2)

theorem section_of_valid (h : R.Valid x) : R.ray x ∈ R.sectionSet := by
  refine ⟨R.valid_scale h (inv_pos.mpr h.slow),?_⟩
  change R.J ((R.J x.1 R.C)⁻¹ • x.1) R.C = 1
  rw [R.sym,map_smul,smul_eq_mul,R.sym R.C]
  exact inv_mul_cancel₀ h.slow.ne'

theorem ray_identical (x : V × ℝ) {c : ℝ} (e : 0 < c) :
    R.ray (c • x.1,x.2) = R.ray x := by
  have a : R.J (c • x.1) R.C = c * R.J x.1 R.C := R.pencil.scale_left _ _ _
  simp only [ray,a,smul_smul]
  rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ e.ne',mul_one]

end Pair

end
end EPI.RayPair
