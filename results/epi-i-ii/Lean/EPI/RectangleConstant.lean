import EPI.WeightedGraph

/-! In any field, the constant equations on the degree boundary are
consequences of the graph jets. This gives equality of kernels with
all ten rows restored, including when the graph trace vanishes. -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Matrix Polynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q U L : ℕ} {A : Contact → K}

theorem trace_shape (v : Col H Q → K) (hw : Weighted A v U)
    (hd : H+2*Q ≤ 20*U) :
    ∃ t : K, graph v 0 = reflected A ^ U * C t := by
  have dvd := hw 0
  simp only [Nat.mul_zero,Nat.sub_zero] at dvd
  obtain ⟨g,hg⟩ := dvd
  by_cases hz : g = 0
  · exact ⟨0,by rw [hg,hz,map_zero]⟩
  have h := graph_bound v 0
  rw [hg,natDegree_mul (reflected_ne A U) hz,reflected_degree,Nat.sub_zero] at h
  exact ⟨g.coeff 0,hg.trans (congrArg (_ * ·) (eq_C_of_natDegree_eq_zero (by omega)))⟩

theorem branch_sum (A B D : Contact → K) (v : Col H Q → K) (e : Contact) :
    ∑ b, factor A B D e (weight b) 0 * v b = (graph v 0).eval (A e) * B e := by
  rw [graph,eval_finsetSum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [factor,pow_zero,mul_one,eval_monomial,weight,Nat.choose_zero_right,Nat.sub_zero]
  push_cast
  ring

theorem constant_formula (A B D : Contact → K) (v : Col H Q → K) (g i) :
    (constants A B D H Q *ᵥ v) (g,i) =
      (graph v 0).eval (A (g,i,false)) * B (g,i,false) -
      (graph v 0).eval (A (g,i,true)) * B (g,i,true) := by
  have c₀ (b : Col H Q) : (binary K H b.1.val).coeff 0 = 1 := by
    simp [binary,coeff_zero_eq_eval_zero]
  rw [← branch_sum A B D,← branch_sum A B D,← Finset.sum_sub_distrib,mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [constants,of_apply,row,c₀,one_mul,sub_mul]
  rfl

theorem constants_zero (hden : ∀ e, den A e ≠ 0) (v : Col H Q → K)
    (hw : Weighted A v U) (hd : H+2*Q ≤ 20*U) (D : Contact → K) :
    constants A (reciprocal A U) D H Q *ᵥ v = 0 := by
  obtain ⟨t,ht⟩ := trace_shape v hw hd
  have e (b : Contact) : (graph v 0).eval (A b) * reciprocal A U b = t := by
    rw [ht,eval_mul,eval_pow,eval_C,reflected_eval,reciprocal,mul_comm _ t,
      mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (hden b)),mul_one]
  funext ⟨g,i⟩
  rw [constant_formula,e,e,sub_self]
  rfl

theorem kernel_same (sep : Function.Injective (fun e => -A e)) (hden : ∀ e, den A e ≠ 0)
    (H Q U L : ℕ) (hd : H+2*Q ≤ 20*U) :
    ker (matrix A H Q U L).mulVecLin = ker (core A H Q U L).mulVecLin := by
  ext v
  simp only [mem_ker,mulVecLin_apply,matrix,core,full,fromRows_mulVec]
  constructor
  · intro h
    exact funext fun i => congrFun h (.inl i)
  · intro h
    rw [constants_zero hden v (main_weighted sep v h) hd,h]
    funext i
    cases i <;> rfl

theorem rank_same (sep : Function.Injective (fun e => -A e)) (hden : ∀ e, den A e ≠ 0)
    (H Q U L : ℕ) (hd : H+2*Q ≤ 20*U) :
    (matrix A H Q U L).rank = (core A H Q U L).rank := by
  have a := (matrix A H Q U L).mulVecLin.finrank_range_add_finrank_ker
  have b := (core A H Q U L).mulVecLin.finrank_range_add_finrank_ker
  rw [kernel_same sep hden H Q U L hd,finrank_range_mulVecLin] at a
  rw [finrank_range_mulVecLin] at b
  omega

theorem den_nonzero (φ : O →+* K) (e : Contact) : den (φ ∘ point) e ≠ 0 := by
  rw [← map_den]
  exact ((unit_iff.mpr (den_nz e)).map φ).ne_zero

theorem lifted_count (φ : O →+* K) (inj : Function.Injective φ) {n : ℕ}
    (h : ∀ j : Fin 5, Block H Q U L j.val n) (e : (tests U L).length = n)
    (hd : H+2*Q ≤ 20*U) :
    (matrix (φ ∘ point) H Q U L).rank = 5*n ∧
    finrank K (ker (matrix (φ ∘ point) H Q U L).mulVecLin) = (H+1)*(Q+1) - 5*n := by
  have a : (matrix (φ ∘ point) H Q U L).rank = 5*n := by
    apply le_antisymm
    · rw [rank_same (A := φ ∘ point) (point_separated φ inj) (den_nonzero φ) H Q U L hd]
      apply (Matrix.rank_le_card_height _).trans_eq
      simp [Row,e]
    · rw [rank_same (A := φ ∘ point) (point_separated φ inj) (den_nonzero φ) H Q U L hd]
      exact (show 5*n ≤ (complete H Q U L).rank by
        simpa using bound (fun _ => n) h).trans (core_bound φ inj _ _ _ _)
  refine ⟨a,?_⟩
  have b := (matrix (φ ∘ point) H Q U L).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,a,finrank_pi,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at b
  omega

end
end EPI.Roster.Rect
