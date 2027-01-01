import BiranIIRestriction

/-! A rank certificate over a commutative base ring by pivot elimination
    without fractions. Principal nonvanishing works for every specialization. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {R K I J : Type*} [CommRing R] [Field K] [Fintype J]

def specializeRows (M : I → J → R) (f : R →+* K) :
    (J → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i => ∑ j, f (M i j) • (proj j : (J → K) →ₗ[K] K)

theorem specialize_rows_value (M : I → J → R) (f : R →+* K) (u : J → K) (i : I) :
    specializeRows M f u i = ∑ j, f (M i j) * u j := by
  simp only [specializeRows,pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

def pivotRows (M : I → J → R) (i : I) (j : J) (l : I) (d : J) :=
  M i j * M l d - M l j * M i d

def eliminate (v : I → K) (i : I) : (I → K) →ₗ[K] (I → K) :=
  v i • LinearMap.id - (proj i : (I → K) →ₗ[K] K).smulRight v

theorem eliminate_value (v w : I → K) (i : I) :
    eliminate v i w = v i • w - w i • v := rfl

theorem eliminate_kernel (v : I → K) (i : I) (h : v i ≠ 0) :
    ker (eliminate v i) = Submodule.span K {v} := by
  ext w
  rw [mem_ker, eliminate_value,sub_eq_zero,Submodule.mem_span_singleton]
  constructor
  · intro hh
    exact ⟨(v i)⁻¹ * w i, by rw [mul_smul,← hh,inv_smul_smul₀ h]⟩
  · rintro ⟨c,rfl⟩
    rw [Pi.smul_apply,smul_eq_mul,← mul_smul,mul_comm]


theorem pivot_identity (M : I → J → R) (f : R →+* K) (i : I) (j : J) :
    specializeRows (pivotRows M i j) f =
      (eliminate (fun l => f (M l j)) i).comp (specializeRows M f) := by
  apply LinearMap.ext
  intro x
  funext l
  rw [specialize_rows_value,comp_apply,eliminate_value]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,specialize_rows_value,pivotRows,
    map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  rw [mul_comm _ (f (M l j))]

theorem column_in_range (M : I → J → R) (f : R →+* K) (j : J) :
    (fun l => f (M l j)) ∈ range (specializeRows M f) := by
  classical
  refine ⟨Pi.single j 1,?_⟩
  funext i
  rw [specialize_rows_value]
  simp [Pi.single_apply]

theorem pivot_rank [Fintype I] (M : I → J → R) (f : R →+* K) (i : I) (j : J)
    (h : f (M i j) ≠ 0) :
    finrank K (range (specializeRows (pivotRows M i j) f)) + 1 =
      finrank K (range (specializeRows M f)) := by
  let v := fun l => f (M l j)
  have hv : v ≠ 0 := fun e => h (congrFun e i)
  have hs : Submodule.span K {v} ≤ range (specializeRows M f) :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (column_in_range M f j)
  have e := image_kernel (eliminate v i) (range (specializeRows M f))
  rw [eliminate_kernel v i h,inf_eq_right.mpr hs,finrank_span_singleton hv] at e
  rw [pivot_identity,LinearMap.range_comp]
  exact e

end
end BiranII
