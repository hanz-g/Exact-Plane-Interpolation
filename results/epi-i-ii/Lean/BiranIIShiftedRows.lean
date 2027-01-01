import BiranIIFirst
import BiranIIFilterRows

/-! Pull an arbitrary scalar row back through a projection and division
    by a power of t, and then stack the rows. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W S : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
    (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    {j : ℕ} (E : ℕ → V →ₗ[K] W)

theorem shifted_row_kernel [IsFractionRing (PowerSeries K) L] (π : W →ₗ[K] S)
    (h : ∀ i < j, ∀ x, π (E i x) = 0) :
    ker (genericMap L E) ≤ ker (genericMap L (fun i => π.comp (E (i+j)))) := by
  intro x hx
  rw [mem_ker] at hx ⊢
  funext c
  have g := congrFun hx (c.comp π)
  rw [generic_apply] at g ⊢
  simp only [row_shift E π h, map_mul, mul_assoc, ← Finset.mul_sum, Pi.zero_apply] at g
  have hX : algebraMap (PowerSeries K) L (PowerSeries.X ^ j) ≠ 0 :=
    fun he => pow_ne_zero j PowerSeries.X_ne_zero (IsFractionRing.to_map_eq_zero_iff.mp he)
  exact (mul_eq_zero.mp g).resolve_left hX

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
  (A : ∀ i, ℕ → V →ₗ[K] Y i)

omit [FiniteDimensional K V] in
theorem stacked_rows [DecidableEq ι] (v : V) (c : (∀ i, Y i) →ₗ[K] K) :
    rowSeries (fun d => LinearMap.pi (fun i => A i d)) v c =
      ∑ i, rowSeries (A i) v (c.comp (single K Y i)) := by
  ext d
  rw [map_sum]
  simp only [row_coeff,comp_apply,← map_sum,single_apply]
  exact congrArg c (Finset.univ_sum_single (LinearMap.pi (fun i => A i d) v)).symm

theorem stacked_kernel (h : ∀ i, ker (genericMap L E) ≤ ker (genericMap L (A i))) :
    ker (genericMap L E) ≤ ker (genericMap L (fun d => LinearMap.pi (fun i => A i d))) := by
  classical
  intro x hx
  rw [mem_ker]
  funext c
  rw [generic_apply]
  simp only [stacked_rows,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ =>
    (generic_apply L (A i) x (c.comp (single K Y i))).symm.trans
      (congrFun (mem_ker.mp (h i hx)) _)
end
end BiranII
