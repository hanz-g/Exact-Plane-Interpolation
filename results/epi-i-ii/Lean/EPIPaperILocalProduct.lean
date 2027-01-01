import EPIPaperILocalDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Bilinear evaluation commutes with homogeneous multiplication by a linear form. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

variable {a} {L p : Binary K} (t : K)

theorem split_linear (h : L.natDegree ≤ 1) :
    ∃ c d : PowerSeries K, L = C c * (X-C r) + C d := by
  obtain ⟨c,d,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h
  refine ⟨c,c*r+d,?_⟩
  rw [map_add,map_mul]
  ring

theorem eval_linear (c d : PowerSeries K) (h : p.natDegree ≤ a) :
    read r (a+1) t ((C c * (X-C r) + C d)*p) =
    (c*PowerSeries.C t + d*PowerSeries.X) * read r a t p := by
  rw [add_mul,map_add,mul_assoc,read_scalar,read_linear,read_scalar,read_grow _ _ h]
  ring

theorem read_one (c d : PowerSeries K) :
    read r 1 t (C c * (X-C r) + C d) = c*PowerSeries.C t + d*PowerSeries.X := by
  simpa only [mul_one,read_base,eval_one] using
    eval_linear r t c d (a:=0) (p:=1) (by simp)

theorem read_factor (v : L.natDegree ≤ 1) (h : p.natDegree ≤ a) :
    read r (a+1) t (L*p) = read r 1 t L * read r a t p := by
  obtain ⟨c,d,rfl⟩ := split_linear r v
  rw [eval_linear r t _ _ h,read_one]

theorem degree_pow (v : L.natDegree ≤ 1) (n : ℕ) :
    (L^n).natDegree ≤ n := natDegree_pow_le.trans ((Nat.mul_le_mul_left n v).trans_eq (mul_one n))

theorem read_power (v : L.natDegree ≤ 1) (n : ℕ) :
    read r n t (L^n) = (read r 1 t L)^n := by
  induction n with
  | zero => simp [read_base]
  | succ i h =>
    rw [pow_succ',read_factor r t v (degree_pow v i),h,pow_succ']

end Binary

end
end EPI.MovingZero
