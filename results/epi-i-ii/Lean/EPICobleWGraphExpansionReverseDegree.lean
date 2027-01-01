import EPIPaperICobleWCanonicalGraphRowExpansion
import EPICobleOriginalManuscriptDegreeRows
import EPIProductTwistCoefficientBoxDegree
/-! The converse graph expansion and exhaustive high X-degree rows
in §13.2. These are purely algebraic and establish the other
direction needed to use ordinary rectangle rank certificates. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open Polynomial
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

private theorem graph_factor_sub (K : Type u) [Field K] :
    Z K-(Y K)^2 = (Polynomial.X : WChartRing K)-Polynomial.C ((Polynomial.X : K[X])^2) := by
  change Polynomial.X-(Polynomial.C (Polynomial.X : K[X]))^2 =
    Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)
  rw [map_pow]

private theorem graph_factor_add (K : Type u) [Field K] :
    Z K-(Y K)^2 = (Polynomial.X : WChartRing K)+Polynomial.C (-((Polynomial.X : K[X])^2)) := by
  rw [graph_factor_sub K,map_neg,sub_eq_add_neg]

theorem original_graph_expanded_rows_readback (p : ℕ) (rows : Fin (p+1) → K[X])
    (j : Fin (p+1)) :
    originalCanonicalGraphRows K p (originalGraphExpandedPolynomial K p rows) j=rows j := by
  classical
  change (Polynomial.taylor ((Polynomial.X : K[X])^2)
    (originalGraphExpandedPolynomial K p rows)).coeff j.val = _
  rw [originalGraphExpandedPolynomial,map_sum,Polynomial.finsetSum_coeff]
  simp only [graph_factor_sub K,Polynomial.taylor_mul,Polynomial.taylor_C,
    Polynomial.taylor_pow,Polynomial.taylor_X_sub_C]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro i _ hi
    have hne : j.val≠i.val := fun h => hi (Fin.ext h.symm)
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right hne,mul_zero]

theorem original_graph_expanded_ordinary_coefficient (p : ℕ)
    (rows : Fin (p+1) → K[X]) (k : ℕ) :
    (originalGraphExpandedPolynomial K p rows).coeff k =
      ∑ j : Fin (p+1), rows j *
        ((-((Polynomial.X : K[X])^2))^(j.val-k)*(j.val.choose k : K[X])) := by
  rw [originalGraphExpandedPolynomial,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [graph_factor_add K,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]

theorem original_graph_expanded_outer_degree (p : ℕ) (rows : Fin (p+1) → K[X]) :
    (originalGraphExpandedPolynomial K p rows).natDegree≤p := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [original_graph_expanded_ordinary_coefficient K p rows k]
  apply Finset.sum_eq_zero
  intro j _
  have hlt : j.val<k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero,mul_zero]

theorem original_graph_expanded_inner_degree (h p : ℕ) (rows : Fin (p+1) → K[X])
    (hr : ∀ j, (rows j).natDegree≤h+2*(p-j.val)) (k : ℕ) :
    ((originalGraphExpandedPolynomial K p rows).coeff k).natDegree≤h+2*(p-k) := by
  rw [original_graph_expanded_ordinary_coefficient K p rows k]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  by_cases hj : k≤j.val
  · have hD : ((-((Polynomial.X : K[X])^2))^(j.val-k)*
        (j.val.choose k : K[X])).natDegree≤2*(j.val-k) := by
      refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Polynomial.natDegree_pow,Polynomial.natDegree_neg,
        Polynomial.natDegree_X,Polynomial.natDegree_natCast,mul_one,add_zero]
      omega
    exact Polynomial.natDegree_mul_le.trans ((add_le_add (hr j) hD).trans (by omega))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj),Nat.cast_zero,mul_zero,mul_zero,
      Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem original_graph_degree_rows_complete_of_prebounds (h p : ℕ) (G : WChartRing K)
    (hP : G.natDegree≤p) (hCoe : ∀ k, (G.coeff k).natDegree≤h+2*(p-k))
    (hRows : originalGraphDegreeRowsLinear K h p G=0) :
    G∈coefficientBox K h p := by
  apply (mem_coefficientBox_iff_degree_bounds K h p G).mpr
  refine ⟨hP,fun k => ?_⟩
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hk : k≤p
  · by_cases hBeyond : h+2*(p-k)<n
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hCoe k).trans_lt hBeyond)
    · let j : Fin (p+1) := ⟨k,by omega⟩
      let i : Fin (2*(p-j.val)) := ⟨n-(h+1),by dsimp [j]; omega⟩
      have he := congrFun hRows ⟨j,i⟩
      change (G.coeff k).coeff (h+1+(n-(h+1)))=0 at he
      rw [show h+1+(n-(h+1))=n by omega] at he
      exact he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt (Nat.lt_of_not_ge hk)),
      Polynomial.coeff_zero]

end EPIPaperI.CobleWBranchSeries
