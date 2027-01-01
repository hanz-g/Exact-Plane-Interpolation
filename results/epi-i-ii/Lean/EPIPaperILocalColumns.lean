import EPIPaperILocalTensor

/-! Explicit columns with determinant a fixed unit up to sign. Any shear in the killed direction is allowed. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

variable (t : K) (d h : PowerSeries K)

def root := C PowerSeries.X * (X-C r) + C (-PowerSeries.C t)
def first := C d * root r t
def second := C (PowerSeries.C t⁻¹) * (X-C r) + C h * root r t

theorem degree_const (v : PowerSeries K) {p : Binary K} (g : p.natDegree ≤ 1) :
    (C v*p).natDegree ≤ 1 :=
  natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact g)

theorem degree_root : (root r t).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  refine max_le (degree_const _ (natDegree_X_sub_C r).le) ?_
  simp

theorem root_ne (v : t ≠ 0) : root r t ≠ 0 := by
  intro e
  have b := congrArg (eval r) e
  simp [root,v] at b

theorem root_read : read r 1 t (root r t) = 0 := by
  rw [root,read_one]
  ring

theorem columns (v : t ≠ 0) (g : d ≠ 0) :
    Columns r t (first r t d) (second r t h) := by
  have e := degree_root r t
  refine ⟨degree_const d e,?_,mul_ne_zero (C_ne_zero.mpr g) (root_ne r t v),?_,?_⟩
  · exact (natDegree_add_le _ _).trans
      (max_le (degree_const _ (natDegree_X_sub_C r).le) (degree_const _ e))
  · rw [first,read_scalar,root_read,mul_zero]
  have b : read r 1 t (X-C r) = PowerSeries.C t := by
    simpa only [mul_one,read_base,eval_one] using read_linear r 0 t 1
  rw [second,map_add,read_scalar,read_scalar,root_read,mul_zero,add_zero,b,← map_mul,
    inv_mul_cancel₀ v,map_one]

end Binary

end
end EPI.MovingZero
