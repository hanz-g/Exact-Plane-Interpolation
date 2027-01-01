import BiranIIMulti

/-! Attainment of the simultaneous maximum on actual families of trace maps. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {S B : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] [∀ i, FiniteDimensional K (B i)]
  [∀ i, FiniteDimensional K (S i)]

def traceImages (D : ∀ i, Set (B i →ₗ[K] S i)) (i : ι) : Set (Submodule K (S i)) :=
  {U | ∃ s ∈ D i, range s = U}

/-- No generic choices are needed for the lower bound in the central fiber. -/
theorem central_lower (r : ∀ i, V →ₗ[K] S i) (s : ∀ i, B i →ₗ[K] S i)
    (J : Finset ι) :
    (∑ i, (finrank K (ker (s i)) : ℤ)) + outerCount r J -
      ∑ i ∈ Finset.univ \ J, (codim (range (s i)) : ℤ) ≤
      (finrank K (multiSeam r s) : ℤ) := by
  have h := every_position r (fun i => range (s i)) Finset.univ ∅ J (Finset.subset_univ J)
  unfold restrictedCount zerosOn at h
  rw [Finset.empty_union, common_empty, inf_top_eq] at h
  rw [multi_dim, Int.natCast_add, Nat.cast_sum]
  omega

/-- The linear identity (3.1), obtained for a common admissible configuration.
    Selectability in binary trace spaces and the identification with a
    geometric family are not assumed to follow from linear algebra. -/
theorem central_attain (r : ∀ i, V →ₗ[K] S i) (D : ∀ i, Set (B i →ₗ[K] S i))
    (c : ι → ℕ) (h : ∀ i, selects (traceImages D) c i) :
    ∃ s : ∀ i, B i →ₗ[K] S i,
      (∀ i, s i ∈ D i ∧ codim (range (s i)) = c i) ∧
        bestCorner (outerCount r) (fun i => (c i : ℤ)) Finset.univ ∅
          ((finrank K (multiSeam r s) : ℤ) - ∑ i, (finrank K (ker (s i)) : ℤ)) := by
  obtain ⟨W,hw,best⟩ := independent_restrictions r (traceImages D) c h
  have leg (i : ι) : ∃ s ∈ D i, range s = W i := (hw i).1
  choose s member realize using leg
  refine ⟨s, fun i => ⟨member i, (congrArg codim (realize i)).trans (hw i).2⟩, ?_⟩
  rw [multi_dim, Int.natCast_add, Nat.cast_sum, funext realize, add_sub_cancel_left]
  exact best

end
end BiranII
