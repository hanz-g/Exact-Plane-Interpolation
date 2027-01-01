import BiranIIOneBadPolynomial

/-! An explicit exceptional set in the given affine coordinate. -/
namespace BiranII.BinaryTest
open EPIShared.BinaryFlag Matrix Polynomial Module
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {u v n : ℕ}

def cost (U : Submodule K (Fin n → K)) : ℕ := finrank K U * (n - finrank K U)

theorem interchange (t : K) (U V : Submodule K (Fin n → K)) :
    transverse U (V.map (twist n t).toLinearMap) ↔
      transverse V (U.map (twist n t).toLinearMap) := by
  have rev : (V.map (twist n t).toLinearMap).map (twist n t).toLinearMap = V := by
    rw [← Submodule.map_comp]
    have e : (twist n t).toLinearMap.comp (twist n t).toLinearMap = LinearMap.id := by
      exact LinearMap.ext (twice t)
    rw [e,Submodule.map_id]
  rw [← transverse_map U _ (twist n t), rev]
  unfold transverse
  rw [inf_comm,add_comm]

theorem test [CharZero K] (U V : Submodule K (Fin n → K)) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ 2 * min (cost U) (cost V) ∧
      ∀ t, ¬ P.IsRoot t → transverse U (V.map (twist n t).toLinearMap) := by
  rcases le_total (cost U) (cost V) with h|h
  · rw [min_eq_left h]
    obtain ⟨P,a,b,f⟩ := right_test V U
    exact ⟨P,a,b,fun t ht => (interchange t U V).mpr (f t ht)⟩
  · rw [min_eq_right h]
    exact right_test U V

theorem bad_parameters [CharZero K] (U V : Submodule K (Fin n → K)) :
    ∃ S : Finset K, S.card ≤ 2 * min (cost U) (cost V) ∧
      ∀ t ∉ S, transverse U (V.map (twist n t).toLinearMap) := by
  classical
  obtain ⟨P,a,b,f⟩ := test U V
  refine ⟨P.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' P).trans b), ?_⟩
  intro t ht
  exact f t fun h => ht (Multiset.mem_toFinset.mpr ((mem_roots a).mpr h))

theorem select [CharZero K] (U V : Submodule K (Fin n → K)) (S : Finset K)
    (h : 2 * min (cost U) (cost V) < S.card) :
    ∃ t ∈ S, transverse U (V.map (twist n t).toLinearMap) := by
  obtain ⟨B,b,f⟩ := bad_parameters U V
  obtain ⟨t,ht,nt⟩ := Finset.not_subset.mp (show ¬ S ⊆ B from fun e =>
    (b.trans_lt h).not_ge (Finset.card_le_card e))
  exact ⟨t, ht, f t nt⟩

theorem finite_family [CharZero K] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (U V : ∀ i, Submodule K (Fin (d i) → K)) :
    ∃ B : Finset K, B.card ≤ ∑ i, 2 * min (cost (U i)) (cost (V i)) ∧
      ∀ t ∉ B, ∀ i, transverse (U i) ((V i).map (twist (d i) t).toLinearMap) := by
  classical
  choose W b f using fun i => bad_parameters (U i) (V i)
  refine ⟨Finset.univ.biUnion W, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => b i), ?_⟩
  intro t ht i
  exact f i t fun h => ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)

end
end BiranII.BinaryTest
