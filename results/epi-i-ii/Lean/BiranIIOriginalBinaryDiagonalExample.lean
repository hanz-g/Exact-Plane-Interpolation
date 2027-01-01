import BiranIIOriginalBinarySimultaneousRestrictions

/-! The printed diagonal warning at the end of II Lemma 2.5.
For any line in the degree-one binary forms, independent actual
GL2 frames give zero intersection on a nonempty principal open,
while the diagonal has dimension one for every frame. -/
namespace BiranII.OriginalBinaryDiagonalExample
open BiranII BiranII.OriginalBinarySimultaneousRestrictions Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_binary_diagonal_line_example
    {K : Type*} [Field K] [CharZero K]
    (W : Submodule K (Layer K 1)) (hW : finrank K W = 1) :
    generalFrames (fun g : Fin 2 → (K × K) ≃ₗ[K] (K × K) =>
      finrank K ((W.map (binaryColumns (g 0 (0,1)) (g 0 (1,0)) 1)) ⊓
        (W.map (binaryColumns (g 1 (0,1)) (g 1 (1,0)) 1)) : Submodule K (Layer K 1)) = 0) ∧
    ∀ g : (K × K) ≃ₗ[K] (K × K),
      finrank K ((W.map (binaryColumns (g (0,1)) (g (1,0)) 1)) ⊓
        (W.map (binaryColumns (g (0,1)) (g (1,0)) 1)) : Submodule K (Layer K 1)) = 1 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let d : Fin 2 → ℕ := fun _ => 1
  let r : ∀ i : Fin 2, Layer K 1 →ₗ[K] Layer K (d i) := fun _ => LinearMap.id
  let Ws : ∀ i : Fin 2, Submodule K (Layer K (d i)) := fun _ => W
  have hc (i : Fin 2) : codim (Ws i) = 1 := by
    change codim W = 1
    unfold codim
    rw [hW]
    simp [Layer]
  have hEmpty : outerCount r ∅ = 2 := by
    unfold outerCount zerosOn
    rw [common_empty]
    simp [Layer]
  have hNonempty (J : Finset (Fin 2)) (hJ : J.Nonempty) : outerCount r J = 0 := by
    have hz : zerosOn r J = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro v hv
      obtain ⟨i,hi⟩ := hJ
      have he := (mem_common (fun j => ker (r j)) J v).mp hv i hi
      change v = 0 at he
      exact (Submodule.mem_bot K).mpr he
    unfold outerCount
    rw [hz]
    simp
  have hBound (J : Finset (Fin 2)) :
      corner (outerCount r) (fun i => (codim (Ws i) : ℤ)) J ≤ 0 := by
    unfold corner
    by_cases hJ : J = ∅
    · rw [hJ,hEmpty,Finset.sdiff_empty]
      simp [hc]
    · rw [hNonempty J (Finset.ne_empty_iff_nonempty.mp hJ)]
      change (0 : ℤ) - (∑ i ∈ Finset.univ \ J, (codim (Ws i) : ℤ)) ≤ 0
      exact sub_nonpos.mpr (Finset.sum_nonneg fun i _ => Int.natCast_nonneg _)
  constructor
  · obtain ⟨δ,hδ,hOpen⟩ := actual_original_binary_simultaneous_restrictions (d := d) r Ws
    refine ⟨δ,hδ,?_⟩
    intro g hg
    obtain ⟨J,hJ⟩ := (best_iff.mp (hOpen g hg)).2
    have ht := hBound J
    rw [hJ] at ht
    have hzero : finrank K (accepted r (originalBinaryFrameSubspace Ws g) Finset.univ) = 0 := by
      omega
    have hAcc : accepted r (originalBinaryFrameSubspace Ws g) Finset.univ =
        ((W.map (binaryColumns (g 0 (0,1)) (g 0 (1,0)) 1)) ⊓
        (W.map (binaryColumns (g 1 (0,1)) (g 1 (1,0)) 1)) : Submodule K (Layer K 1)) := by
      ext v
      simp [accepted,mem_common,r,Ws,d,originalBinaryFrameSubspace,Fin.forall_fin_two]
    rwa [hAcc] at hzero
  · intro g
    rw [inf_idem]
    have hSurj : Function.Surjective (changeColumns (g (0,1)) (g (1,0))) := by
      have h : changeColumns (g (0,1)) (g (1,0)) = g.toLinearMap :=
        recover_columns g.toLinearMap
      rw [h]
      exact g.surjective
    have hInj := binary_column_injective hSurj 1
    exact ((Submodule.equivMapOfInjective _ hInj W).symm.finrank_eq).trans hW

end
end BiranII.OriginalBinaryDiagonalExample
