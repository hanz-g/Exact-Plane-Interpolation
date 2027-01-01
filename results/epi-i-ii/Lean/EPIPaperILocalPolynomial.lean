import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import EPIPaperIMovingTwoRanks

/-! A single local binary chart for evaluation at a moving zero. The power series variable is the curve parameter. The outer indeterminate is the binary slope. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

abbrev Binary (K : Type*) [Field K] := Polynomial (PowerSeries K)

namespace Binary
open Polynomial
variable (r : PowerSeries K)

def row (i : ℕ) : Binary K →ₗ[K] PowerSeries K :=
  ((lcoeff (PowerSeries K) i).comp (taylor r)).restrictScalars K

theorem row_apply (i : ℕ) (p : Binary K) :
    row r i p = (taylor r p).coeff i := rfl

def read (a : ℕ) (t : K) : Binary K →ₗ[K] PowerSeries K :=
  ∑ j ∈ Finset.range (a+1), t^j • ((LinearMap.mulLeft K (PowerSeries.X ^ (a-j))).comp
    (row r j))

theorem read_apply (a : ℕ) (t : K) (p : Binary K) :
    read r a t p = expansion a (row r) t p := by
  simp only [read,expansion,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply]

theorem at_zero (a : ℕ) (p : Binary K) :
    read r a 0 p = PowerSeries.X ^ a * p.eval r := by
  rw [read_apply,expansion,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [row_apply,taylor_coeff_zero]
  intro i _ e
  rw [zero_pow e,zero_smul]

theorem at_zero_iff (a : ℕ) (p : Binary K) :
    read r a 0 p = 0 ↔ X - C r ∣ p := by
  rw [at_zero,mul_eq_zero,or_iff_right (pow_ne_zero _ PowerSeries.X_ne_zero),
    dvd_iff_isRoot,IsRoot.def]

def fibre (p : Binary K) : K[X] := p.map PowerSeries.constantCoeff

theorem residue (i : ℕ) (p : Binary K) :
    PowerSeries.coeff 0 (row r (i+1) ((X-C r)*p)) =
    (taylor (PowerSeries.constantCoeff r) (fibre p)).coeff i := by
  rw [row_apply,taylor_mul,taylor_X_sub_C,coeff_X_mul,PowerSeries.coeff_zero_eq_constantCoeff,
    fibre,← map_taylor,coeff_map]

end Binary

end
end EPI.MovingZero
