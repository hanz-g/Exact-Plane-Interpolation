import EPIPaperIRayCriterion

/-! The ratio parameter on the affine line of classes of canonical intersection one. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

theorem ratio_rate (h : R.rate t ≠ 0) : R.ratio (R.rate t)⁻¹ = t := by
  have d := R.κpos.ne'
  rw [ratio,div_eq_iff (mul_ne_zero d (inv_ne_zero h))]
  field_simp
  unfold rate
  ring

theorem rate_ratio (h : a ≠ 0) : R.rate (R.ratio a) = a⁻¹ := by
  have d := R.κpos.ne'
  rw [rate,ratio]
  field_simp
  ring

theorem line_eq (h : R.rate t ≠ 0) :
    R.pencil.line (R.rate t)⁻¹ = (R.rate t)⁻¹ • R.Y t := by
  change R.Z + _ • R.L = _
  have e : R.κ⁻¹ - (R.rate t)⁻¹*(R.k/R.κ) = (R.rate t)⁻¹*t := by
    have d := R.κpos.ne'
    field_simp
    unfold rate
    ring
  simp only [Z,L,Y,smul_sub,smul_add,smul_smul,← e,sub_smul]
  abel

theorem ratio_line (h : a ≠ 0) : R.pencil.line a = a • R.Y (R.ratio a) := by
  have o := R.line_eq (t:=R.ratio a) (by rw [R.rate_ratio h];exact inv_ne_zero h)
  rwa [R.rate_ratio h,inv_inv] at o

def coeff (u : V) (t : ℝ) := -2 * R.J u (R.Y t) / R.pencil.sq (R.Y t)
def raw (u : V) (t : ℝ) := u + R.coeff u t • R.Y t
def size (u : V) (t : ℝ) := R.coeff u t * R.rate t

theorem coeff_scale (u : V) (t c : ℝ) : R.coeff (c • u) t = c * R.coeff u t := by
  rw [coeff,R.sym (c • u),map_smul,smul_eq_mul,coeff,R.sym u]
  ring

theorem raw_scale (u : V) (t c : ℝ) : R.raw (c • u) t = c • R.raw u t := by
  rw [raw,R.coeff_scale,raw,smul_add,smul_smul]

theorem size_scale (u : V) (t c : ℝ) : R.size (c • u) t = c * R.size u t := by
  rw [size,R.coeff_scale,size,mul_assoc]

theorem raw_degree (perp : R.J R.K u = 0) (t : ℝ) : R.J R.K (R.raw u t) = R.size u t := by
  rw [raw,map_add,perp,zero_add,map_smul,smul_eq_mul,size,Y,map_add,map_smul,smul_eq_mul]
  unfold rate k κ
  ring

end Pair

end
end EPI.RayPair
