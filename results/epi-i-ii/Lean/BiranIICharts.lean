import BiranIIPrincipalRank
import BiranIIValuation

/-! Specialization from a formal arc in a chart to a principal locus
    in the chart. Both matrices use the same actual linear system. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {R K V W : Type*} [CommRing R] [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

theorem specialize_basis (D : V →ₗ[K] W)
    (M : Fin (finrank K W) → Fin (finrank K V) → R) (f : R →+* K)
    (he : ∀ i j, f (M i j) = (finBasis K W).coord i (D (finBasis K V j))) :
    finrank K (ker (specializeRows M f)) = finrank K (ker D) := by
  let e := (finBasis K V).equivFun
  let b := (finBasis K W).equivFun
  have h (x : V) : specializeRows M f (e x) = b (D x) := by
    funext i
    rw [specialize_rows_value]
    have z := congrArg (fun y => (finBasis K W).coord i (D y)) ((finBasis K V).sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at z
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) z
    rw [he,mul_comm]
    rfl
  have m : (ker D).map e.toLinearMap = ker (specializeRows M f) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [mem_ker]
      exact (h x).trans (by rw [mem_ker.mp hx,map_zero])
    · intro hy
      obtain ⟨x,rfl⟩ := e.surjective y
      refine ⟨x,mem_ker.mpr (b.injective ?_),rfl⟩
      rw [← h,map_zero]
      exact mem_ker.mp hy
  rw [← m,LinearEquiv.finrank_map_eq]

theorem specialize_arc (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    (E : ℕ → V →ₗ[K] W) (M : Fin (finrank K W) → Fin (finrank K V) → R)
    (f : R →+* L) (he : ∀ i j, f (M i j) =
      algebraMap (PowerSeries K) L (rowSeries E (finBasis K V j) ((finBasis K W).coord i))) :
    ker (specializeRows M f) = ker (genericMap L E) := by
  rw [coordinate_kernel]
  congr 1
  apply LinearMap.ext
  intro u
  funext i
  rw [specialize_rows_value]
  change _ = genericMap L E u ((finBasis K W).coord i)
  rw [generic_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [he]

end
end BiranII
