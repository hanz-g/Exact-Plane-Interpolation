import BiranIISeries

/-! The formal linear system has the same kernel when tested only against
    a fixed coordinate basis. In particular the generic nullity is at
    least the elementary dimension count. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem row_coordinates (E : ℕ → V →ₗ[K] W) (x : V) (c : W →ₗ[K] K) :
    ∑ j, PowerSeries.C (c (finBasis K W j)) *
      rowSeries E x ((finBasis K W).coord j) = rowSeries E x c := by
  ext d
  simp only [map_sum,PowerSeries.coeff_C_mul,row_coeff,Basis.coord_apply]
  have h := congrArg c ((finBasis K W).sum_repr (E d x))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h

variable (L : Type*) [Field L] [Algebra (PowerSeries K) L] [FiniteDimensional K V]

def coordinateMap (E : ℕ → V →ₗ[K] W) :
    (Fin (finrank K V) → L) →ₗ[L] (Fin (finrank K W) → L) :=
  LinearMap.pi (fun i => (proj ((finBasis K W).coord i)).comp (genericMap L E))

theorem generic_coordinates (E : ℕ → V →ₗ[K] W) (u : Fin (finrank K V) → L)
    (c : W →ₗ[K] K) :
    genericMap L E u c = ∑ j,
      algebraMap (PowerSeries K) L (PowerSeries.C (c (finBasis K W j))) *
        coordinateMap L E u j := by
  rw [generic_apply]
  simp only [coordinateMap,pi_apply,comp_apply,proj_apply,generic_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← row_coordinates E (finBasis K V i) c, map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,mul_assoc]

theorem coordinate_kernel (E : ℕ → V →ₗ[K] W) :
    ker (genericMap L E) = ker (coordinateMap L E) := by
  ext u
  rw [mem_ker,mem_ker]
  constructor
  · intro h
    funext j
    exact congrFun h ((finBasis K W).coord j)
  · intro h
    funext c
    simp only [generic_coordinates L E u c,h,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

theorem fraction_lower (E : ℕ → V →ₗ[K] W) {χ : ℤ} (h : χ ≤ (finrank K V : ℤ)) :
    max (χ - (finrank K W : ℤ)) 0 ≤ (finrank L (ker (genericMap L E)) : ℤ) := by
  rw [coordinate_kernel]
  have e := (coordinateMap L E).finrank_range_add_finrank_ker
  have z := (range (coordinateMap L E)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at e z
  omega

end
end BiranII
