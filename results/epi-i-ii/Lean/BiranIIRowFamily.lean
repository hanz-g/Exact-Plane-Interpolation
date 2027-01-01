import BiranIIRowShift

/-! Restriction of a formal matrix to dependent groups of rows. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
  {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

theorem rows_family_iff (E : ℕ → V →ₗ[K] (∀ i, Y i)) (u : Fin (finrank K V) → L) :
    genericMap L E u = 0 ↔ ∀ i, genericMap L (fun j => (proj i).comp (E j)) u = 0 := by
  classical
  constructor
  · intro h i
    funext c
    exact congrFun h (c.comp (proj i))
  · intro h
    funext c
    have e (x : V) : rowSeries E x c =
        ∑ i, rowSeries (fun j => (proj i).comp (E j)) x (c.comp (single K Y i)) := by
      ext d
      rw [map_sum]
      simp only [row_coeff,comp_apply,single_apply,proj_apply,← map_sum]
      exact congrArg c (Finset.univ_sum_single (E d x)).symm
    have r : genericMap L E u c = ∑ i,
        genericMap L (fun j => (proj i).comp (E j)) u (c.comp (single K Y i)) := by
      rw [generic_apply]
      simp only [e,map_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (generic_apply L _ _ _).symm
    simp only [r,h,Pi.zero_apply,Finset.sum_const_zero]

end
end BiranII
