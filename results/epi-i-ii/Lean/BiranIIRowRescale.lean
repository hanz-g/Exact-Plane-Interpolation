import BiranIIRowFamily

/-! A common power of the collision parameter is removable on every
    component, not before taking the generic fiber. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
  [IsFractionRing (PowerSeries K) L]

theorem drop_shift (E : ℕ → V →ₗ[K] W) (j : ℕ) (h : ∀ i < j, ∀ x, E i x = 0)
    (u : Fin (finrank K V) → L) :
    genericMap L E u = 0 ↔ genericMap L (fun i => E (i+j)) u = 0 := by
  have e (x : V) (c : W →ₗ[K] K) :
      rowSeries E x c = PowerSeries.X ^ j * rowSeries (fun i => E (i+j)) x c :=
    row_shift E LinearMap.id h x c
  have hd : algebraMap (PowerSeries K) L (PowerSeries.X ^ j) ≠ 0 :=
    fun he => (pow_ne_zero j PowerSeries.X_ne_zero) (IsFractionRing.to_map_eq_zero_iff.mp he)
  rw [funext_iff,funext_iff]
  apply forall_congr'; intro c
  simp only [generic_apply,e,map_mul,mul_assoc,← Finset.mul_sum,Pi.zero_apply,
    mul_eq_zero,hd,false_or]

end
end BiranII
