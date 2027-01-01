import BiranIIOriginFree

/-! Plane interpolation counts, with a strict degree cutoff d (i.e.
    d = D + 1 for a system of degree D). No free Euler parameter. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K α ι : Type*} [Field K] {k d : ℕ}

def planeDim (n : ι → ℕ) (p : ι → K × K) (d : ℕ) : ℕ :=
  finrank K (ker (atSites n p d))

def planeExact [Fintype ι] (n : ι → ℕ) (p : ι → K × K) (d : ℕ) : Prop :=
  planeDim n p d = tri d - jetLength n

theorem space_lower [Fintype ι] (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    tri d - jetLength n ≤ planeDim n p d := by
  have h := min_kernel (atSites n p d) le_rfl
  rw [target_dimension,lower_dimension] at h
  unfold planeDim
  omega

theorem space_empty (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    planeDim n p d = 0 ↔ Function.Injective (atSites n p d) := by
  rw [planeDim,Submodule.finrank_eq_zero,ker_eq_bot]

theorem space_onto [Fintype ι] (n : ι → ℕ) (p : ι → K × K) (d : ℕ)
    (h : jetLength n ≤ tri d) (he : planeExact n p d) :
    Function.Surjective (atSites n p d) := by
  apply range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have e := (atSites n p d).finrank_range_add_finrank_ker
  unfold planeExact planeDim at he
  rw [target_dimension]
  rw [lower_dimension] at e
  omega

theorem length_union [Fintype α] [Fintype ι] (m : α → ℕ) (n : ι → ℕ) :
    jetLength (Sum.elim m n) = jetLength m + jetLength n := by
  unfold jetLength
  rw [Fintype.sum_sum_type]
  rfl

theorem space_union (m : α → ℕ) (r : α → K × K) (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    ker (atSites (Sum.elim m n) (Sum.elim r p) d) =
    ker ((atSites m r d).prod (atSites n p d)) := by
  rw [ker_prod]
  ext x
  rw [Submodule.mem_inf,mem_ker,mem_ker,mem_ker]
  rw [funext_iff,funext_iff,funext_iff]
  exact ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩,
    fun ⟨h,g⟩ i => by cases i with | inl a => exact h a | inr b => exact g b⟩

variable {S T U : Type*} [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
  [AddCommGroup U] [Module K U]

theorem simultaneous_ker (A : S →ₗ[K] T) (B : S →ₗ[K] U) :
    finrank K (ker (B.comp (ker A).subtype)) = finrank K (ker (A.prod B)) := by
  change finrank K (ker (B.domRestrict (ker A))) = _
  rw [ker_domRestrict,ker_prod]
  exact (Submodule.submoduleOfEquivInf (ker B) (ker A)).finrank_eq

theorem union_dim (m : α → ℕ) (r : α → K × K) (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    planeDim (Sum.elim m n) (Sum.elim r p) d =
      finrank K (ker ((atSites n p d).comp (ker (atSites m r d)).subtype)) := by
  rw [planeDim,space_union,simultaneous_ker]

end
end BiranII
