import EPIPaperILocalSymbol

/-! Homogeneous evaluation at the pair (u, r u + t) in the completed ring, without dividing by u. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

variable (t : K) (p : Binary K)

theorem formula :
    read r a t p = ∑ j ∈ Finset.range (a+1),
      PowerSeries.C t ^ j * (PowerSeries.X ^ (a-j) * (taylor r p).coeff j) := by
  simp only [read_apply,expansion,PowerSeries.smul_eq_C_mul,map_pow,row_apply]

theorem read_base : read r 0 t p = p.eval r := by
  simp [formula,taylor_coeff_zero]

theorem read_scalar (h : PowerSeries K) :
    read r a t (C h*p) = h*read r a t p := by
  rw [formula,formula,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_mul,taylor_C,coeff_C_mul]
  ring

theorem read_linear :
    read r (a+1) t ((X-C r)*p) = PowerSeries.C t * read r a t p := by
  rw [formula,formula,taylor_mul,taylor_X_sub_C,Finset.sum_range_succ',Finset.mul_sum]
  simp only [coeff_X_mul,coeff_X_mul_zero,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.succ_sub_succ_eq_sub,pow_succ']
  ring

variable {a p}

theorem read_grow (h : p.natDegree ≤ a) :
    read r (a+1) t p = PowerSeries.X * read r a t p := by
  rw [formula,formula,Finset.sum_range_succ,coeff_eq_zero_of_natDegree_lt
    (show (taylor r p).natDegree < a+1 by rw [natDegree_taylor];omega),
    mul_zero,mul_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show a+1-j=a-j+1 by omega,pow_succ]
  ring

end Binary

end
end EPI.MovingZero
