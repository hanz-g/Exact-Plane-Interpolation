import BiranIIDetection

/-! Earlier formal rows killed by projection can be divided by the
    corresponding power of the parameter. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  {j : ℕ}

theorem row_shift (E : ℕ → V →ₗ[K] W) (π : W →ₗ[K] S)
    (h : ∀ i < j, ∀ x, π (E i x) = 0) (x : V) (c : S →ₗ[K] K) :
    rowSeries E x (c.comp π) = PowerSeries.X ^ j *
      rowSeries (fun i => π.comp (E (i+j))) x c := by
  ext d
  rw [PowerSeries.coeff_X_pow_mul',row_coeff, row_coeff,comp_apply,comp_apply]
  split
  · next hd => rw [Nat.sub_add_cancel hd]
  · next hd => rw [h d (by omega),map_zero]

variable [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
  [IsFractionRing (PowerSeries K) L]

theorem detects_row (E : ℕ → V →ₗ[K] W) (π : W →ₗ[K] S)
    (h : ∀ i < j, ∀ x, π (E i x) = 0) : detected L E (π.comp (E j)) := by
  intro c
  let d := algebraMap (PowerSeries K) L (PowerSeries.X ^ j)
  have hd : d ≠ 0 := fun he => (pow_ne_zero j PowerSeries.X_ne_zero)
    (IsFractionRing.to_map_eq_zero_iff.mp he)
  refine ⟨d⁻¹ • proj (c.comp π), fun x => rowSeries (fun i => π.comp (E (i+j))) x c,?_,?_⟩
  · intro x
    rw [LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,generic_lift,row_shift E π h,map_mul]
    exact inv_mul_cancel_left₀ hd _
  · intro x
    rw [row_constant,zero_add]

omit [IsFractionRing (PowerSeries K) L] in
theorem detects_joint {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    (E : ℕ → V →ₗ[K] W) (A : ∀ i, V →ₗ[K] Y i)
    (h : ∀ i, detected L E (A i)) : detected L E (LinearMap.pi A) := by
  classical
  intro c
  choose l z hl hz using fun i => h i (c.comp (single K Y i))
  refine ⟨∑ i, l i, fun x => ∑ i, z i x, ?_, ?_⟩
  · intro x
    rw [LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => hl i x
  · intro x
    rw [map_sum]
    simp only [hz,comp_apply,← map_sum,single_apply]
    exact congrArg c (Finset.univ_sum_single (LinearMap.pi A x))

end
end BiranII
