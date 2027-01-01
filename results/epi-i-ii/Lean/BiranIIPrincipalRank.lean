import BiranIIPivot

/-! Principal rank tests over an arbitrary ring, without an irreducibility
    or generic-field hypothesis on the source space. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {R K I J : Type*} [CommRing R] [Field K] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem some_entry (M : I → J → R) (f : R →+* K)
    (h : 0 < finrank K (range (specializeRows M f))) : ∃ i j, f (M i j) ≠ 0 := by
  by_contra! he
  have hz : specializeRows M f = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    simp only [specialize_rows_value,he,zero_mul,Finset.sum_const_zero,
      LinearMap.zero_apply,Pi.zero_apply]
  rw [hz,LinearMap.range_zero,finrank_bot] at h
  omega

theorem principal_rank (L : Type*) [Field L] (M : I → J → R) (f : R →+* K)
    (r : ℕ) (h : r ≤ finrank K (range (specializeRows M f))) :
    ∃ a : R, f a ≠ 0 ∧ ∀ g : R →+* L, g a ≠ 0 → r ≤ finrank L (range (specializeRows M g)) := by
  induction r generalizing M with
  | zero => exact ⟨1, by simp,fun _ _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨i,j,hij⟩ := some_entry M f (by omega)
    have e := pivot_rank M f i j hij
    obtain ⟨a,ha,hg⟩ := ih (pivotRows M i j) (by omega)
    refine ⟨M i j * a,by rw [map_mul]; exact mul_ne_zero hij ha,?_⟩
    intro g hga
    rw [map_mul] at hga
    have e' := pivot_rank M g i j (left_ne_zero_of_mul hga)
    specialize hg g (right_ne_zero_of_mul hga)
    omega

theorem principal_nullity (L : Type*) [Field L] (M : I → J → R) (f : R →+* K) :
    ∃ a : R, f a ≠ 0 ∧ ∀ g : R →+* L, g a ≠ 0 →
      finrank L (ker (specializeRows M g)) ≤ finrank K (ker (specializeRows M f)) := by
  obtain ⟨a,ha,h⟩ := principal_rank L M f _ le_rfl
  refine ⟨a,ha,?_⟩
  intro g hg
  specialize h g hg
  have u := (specializeRows M g).finrank_range_add_finrank_ker
  have v := (specializeRows M f).finrank_range_add_finrank_ker
  rw [finrank_pi] at u v
  omega

end
end BiranII
