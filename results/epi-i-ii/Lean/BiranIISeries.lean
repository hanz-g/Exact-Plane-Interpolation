import BiranIIPath
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! A matrix over K[[s]] with arbitrary finite-dimensional source and target.
    The generic map is computed over its fraction field. Its rows are the
    evaluations by all linear forms rather than only a chosen basis. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def rowSeries (E : ℕ → V →ₗ[K] W) (x : V) (c : W →ₗ[K] K) : PowerSeries K :=
  PowerSeries.mk (fun i => c (E i x))

theorem row_coeff (E : ℕ → V →ₗ[K] W) (x : V) (c : W →ₗ[K] K) (i : ℕ) :
    PowerSeries.coeff i (rowSeries E x c) = c (E i x) := PowerSeries.coeff_mk i _

theorem row_constant (E : ℕ → V →ₗ[K] W) (x : V) (c : W →ₗ[K] K) :
    PowerSeries.constantCoeff (rowSeries E x c) = c (E 0 x) := rfl

variable [FiniteDimensional K V]

theorem row_expand (E : ℕ → V →ₗ[K] W) (x : V) (c : W →ₗ[K] K) :
    ∑ i, PowerSeries.C ((finBasis K V).repr x i) *
      rowSeries E (finBasis K V i) c = rowSeries E x c := by
  ext d
  simp only [map_sum,PowerSeries.coeff_C_mul,row_coeff]
  have h := congrArg (fun y => c (E d y)) ((finBasis K V).sum_repr x)
  simpa only [map_sum,map_smul,smul_eq_mul] using h

variable (L : Type*) [Field L] [Algebra (PowerSeries K) L]

def liftVector (K : Type*) [Field K] [Module K V] [FiniteDimensional K V]
    [Algebra (PowerSeries K) L] (x : V) : Fin (finrank K V) → L :=
  fun i => algebraMap (PowerSeries K) L (PowerSeries.C ((finBasis K V).repr x i))

def genericMap (E : ℕ → V →ₗ[K] W) :
    (Fin (finrank K V) → L) →ₗ[L] ((W →ₗ[K] K) → L) :=
  LinearMap.pi (fun c => ∑ i, algebraMap (PowerSeries K) L (rowSeries E (finBasis K V i) c) •
    (proj i : (Fin (finrank K V) → L) →ₗ[L] L))

theorem generic_apply (E : ℕ → V →ₗ[K] W) (u : Fin (finrank K V) → L) (c : W →ₗ[K] K) :
    genericMap L E u c =
      ∑ i, algebraMap (PowerSeries K) L (rowSeries E (finBasis K V i) c) * u i := by
  simp only [genericMap,pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

theorem generic_lift (E : ℕ → V →ₗ[K] W) (x : V) (c : W →ₗ[K] K) :
    genericMap L E (liftVector L K x) c = algebraMap (PowerSeries K) L (rowSeries E x c) := by
  rw [generic_apply, ← row_expand E x c, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,mul_comm];rfl

end
end BiranII
