import BiranIILine
import Mathlib.Data.Finset.Sort

/-! Pick columns with different leading degrees by recording the possible
leading positions, without choosing an echelon form. -/
namespace EPIShared.BinaryFlag
open BiranII Module Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {n m : ℕ}

theorem index_bound (d : Fin m → ℕ) (mono : StrictMono d) (bound : ∀ i, d i < n)
    (i : Fin m) : d i + m ≤ i.val + n := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.reverseInduction with
    | last => have := bound (Fin.last m); simp only [Fin.val_last]; omega
    | cast i ih =>
      have l := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
      omega

theorem pivot_degrees (U : Submodule K (Fin n → K)) (hm : m ≤ finrank K U) :
    ∃ b : Fin m → Fin n → K, (∀ i, b i ∈ U) ∧ (∀ i, polynomialChart K n (b i) ≠ 0) ∧
      StrictMono (fun i => (polynomialChart K n (b i)).natDegree) ∧
      ∀ i, (polynomialChart K n (b i)).natDegree < n := by
  classical
  let p := polynomialChart K n
  let S := Finset.univ.filter fun j : Fin n =>
    ∃ x ∈ U, p x ≠ 0 ∧ (p x).natDegree = j.val
  let e : U →ₗ[K] (S → K) := LinearMap.pi fun j => (LinearMap.proj j.val).comp U.subtype
  have inj : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    have np : p x ≠ 0 := fun hz =>
      h (Subtype.ext (polynomialChart_injective (hz.trans (map_zero p).symm)))
    have l : (p x).natDegree < n :=
      (natDegree_lt_iff_degree_lt np).mpr (mem_degreeLT.mp ((degreeLTEquiv K n).symm x.val).property)
    let j : Fin n := ⟨_,l⟩
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, x.property, np, rfl⟩
    have a : (p x).coeff (p x).natDegree = 0 :=
      (polynomialChart_coeff x.val j).trans (congrFun hx ⟨j,hj⟩)
    exact leadingCoeff_ne_zero.mpr np (by rwa [coeff_natDegree] at a)
  have le : m ≤ S.card := by
    simpa using hm.trans (LinearMap.finrank_le_finrank_of_injective inj)
  obtain ⟨D,sub,card⟩ := Finset.exists_subset_card_eq le
  let g := D.orderEmbOfFin card
  have exists_pos (i : Fin m) : ∃ x ∈ U, p x ≠ 0 ∧ (p x).natDegree = (g i).val :=
    (Finset.mem_filter.mp (sub (D.orderEmbOfFin_mem card i))).2
  choose b hb nb eb using exists_pos
  refine ⟨b,hb,nb,?_,?_⟩
  · change StrictMono (fun i => (p (b i)).natDegree)
    simp_rw [eb]
    exact fun _ _ h => g.strictMono h
  · intro i
    exact (eb i).trans_lt (g i).isLt

end
end EPIShared.BinaryFlag
