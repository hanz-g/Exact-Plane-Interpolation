import BiranIIOriginalBinarySimultaneousRestrictions

namespace BiranII.OriginalBinarySimultaneousRestrictions.LiteralAudit
open BiranII Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem literal_actual_original_binary_simultaneous_restrictions
    {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (d : ι → ℕ)
    (r : ∀ i, V →ₗ[K] (Fin (d i+1) → K))
    (W : ∀ i, Submodule K (Fin (d i+1) → K)) :
    ∃ P : MvPolynomial ((ι × Bool) × Bool) K,
      (∃ g : ι → (K × K) ≃ₗ[K] (K × K),
        MvPolynomial.eval (components (frameEntries g)) P ≠ 0) ∧
      ∀ g : ι → (K × K) ≃ₗ[K] (K × K),
        MvPolynomial.eval (components (frameEntries g)) P ≠ 0 →
        let H (J : Finset ι) := (finrank K
          (⨅ i ∈ J, LinearMap.ker (r i) : Submodule K V) : ℤ)
        let c (i : ι) := (finrank K (Fin (d i+1) → K) - finrank K (W i) : ℕ)
        let w := (finrank K (⨅ i ∈ (Finset.univ : Finset ι),
          ((W i).map (binaryColumns (g i (0,1)) (g i (1,0)) (d i))).comap (r i)
          : Submodule K V) : ℤ)
        (∀ J ⊆ (Finset.univ : Finset ι),
          H J - ∑ i ∈ Finset.univ \ J, (c i : ℤ) ≤ w) ∧
        ∃ J ⊆ (Finset.univ : Finset ι), H J - ∑ i ∈ Finset.univ \ J, (c i : ℤ) = w := by
  obtain ⟨P,hP,h⟩ := actual_original_binary_simultaneous_restrictions r W
  refine ⟨P,hP,?_⟩
  intro g hg
  have hOpt := best_iff.mp (h g hg)
  constructor
  · intro J _
    exact hOpt.1 J
  · obtain ⟨J,hJ⟩ := hOpt.2
    exact ⟨J,Finset.subset_univ _,hJ⟩

end
end BiranII.OriginalBinarySimultaneousRestrictions.LiteralAudit
