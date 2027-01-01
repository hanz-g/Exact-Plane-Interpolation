import EPIPaperISexticOriginalCobleManuscriptConstraintMatrix
import EPICobleWGraphExpansionReverseDegree

/-! Converse of the literal §13.2 graph matrix comparison.
Its kernel has exactly the dimension of the bounded, weighted,
paired original opposite polynomial space, not just an upper bound.
This is algebra only; no numerical rank evaluation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev PNeg := (originalCobleEulerAllBranchPolynomial K).comp (-Polynomial.X)

def originalCobleManuscriptVectorRows (h p w : ℕ)
    (v : OriginalGraphColumnIndex h p w → K) (j : Fin (p+1)) : K[X] :=
  ∑ k : Fin (originalGraphColumnCount h p w j), Polynomial.C (v ⟨j,k⟩)*Polynomial.X^k.val

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_manuscript_vector_row_coeff (h p w : ℕ)
    (v : OriginalGraphColumnIndex h p w → K) (j : Fin (p+1))
    (k : Fin (originalGraphColumnCount h p w j)) :
    (originalCobleManuscriptVectorRows K h p w v j).coeff k.val = v ⟨j,k⟩ := by
  classical
  rw [originalCobleManuscriptVectorRows,Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro i _ hi
    have hne : k.val≠i.val := fun he => hi (Fin.ext he.symm)
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right hne,mul_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_manuscript_vector_row_degree (h p w : ℕ)
    (v : OriginalGraphColumnIndex h p w → K) (j : Fin (p+1)) :
    (originalCobleManuscriptVectorRows K h p w v j).natDegree≤min (6*w+38*j.val) (h+2*(p-j.val)) := by
  unfold originalCobleManuscriptVectorRows
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  have hk := k.isLt
  change k.val<min (6*w+38*j.val) (h+2*(p-j.val))+1 at hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

def originalCobleManuscriptVectorFactoredRows (h p w : ℕ) (u₀ : ℤ)
    (v : OriginalGraphColumnIndex h p w → K) (j : Fin (p+1)) : K[X] :=
  (PNeg K)^((u₀-2*(j.val : ℤ)).toNat)*originalCobleManuscriptVectorRows K h p w v j

theorem original_Coble_manuscript_vector_reconstruction_as_rows (h p w : ℕ) (u₀ : ℤ)
    (v : OriginalGraphColumnIndex h p w → K) :
    originalCobleManuscriptGraphReconstruction K h p w u₀ v =
      originalGraphExpandedPolynomial K p (originalCobleManuscriptVectorFactoredRows K h p w u₀ v) := by
  have hCoeff : (fun a : OriginalGraphColumnIndex h p w =>
      (originalCobleManuscriptVectorRows K h p w v a.1).coeff a.2.val)=v := by
    funext a
    exact original_Coble_manuscript_vector_row_coeff K h p w v a.1 a.2
  exact (congrArg (originalCobleManuscriptGraphReconstruction K h p w u₀) hCoeff.symm).trans
    (original_Coble_manuscript_graph_reconstructs_bounded_rows K h p w u₀
      (originalCobleManuscriptVectorRows K h p w v)
      (original_Coble_manuscript_vector_row_degree K h p w v))

theorem original_Coble_manuscript_graph_reconstruction_injective (h p w : ℕ) (u₀ : ℤ) :
    Function.Injective (originalCobleManuscriptGraphReconstruction K h p w u₀) := by
  intro v z he
  have hPN : PNeg K≠0 := by
    intro hz
    have hD := original_Coble_opposite_marked_product_natDegree K
    change (PNeg K).natDegree=20 at hD
    rw [hz,Polynomial.natDegree_zero] at hD
    omega
  rw [original_Coble_manuscript_vector_reconstruction_as_rows K h p w u₀ v,
    original_Coble_manuscript_vector_reconstruction_as_rows K h p w u₀ z] at he
  funext a
  have hh := congrArg (fun G : WChartRing K => originalCanonicalGraphRows K p G a.1) he
  simp only [original_graph_expanded_rows_readback] at hh
  change (PNeg K)^((u₀-2*(a.1.val : ℤ)).toNat)*originalCobleManuscriptVectorRows K h p w v a.1 =
    (PNeg K)^((u₀-2*(a.1.val : ℤ)).toNat)*originalCobleManuscriptVectorRows K h p w z a.1 at hh
  have hh' := mul_left_cancel₀ (pow_ne_zero _ hPN) hh
  have hc := congrArg (fun f : K[X] => f.coeff a.2.val) hh'
  exact (original_Coble_manuscript_vector_row_coeff K h p w v a.1 a.2).symm.trans
    (hc.trans (original_Coble_manuscript_vector_row_coeff K h p w z a.1 a.2))

theorem original_Coble_manuscript_vector_factored_row_degree (h p w : ℕ) (u₀ : ℤ)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (v : OriginalGraphColumnIndex h p w → K) (j : Fin (p+1)) :
    (originalCobleManuscriptVectorFactoredRows K h p w u₀ v j).natDegree≤h+2*(p-j.val) := by
  have hP : (PNeg K).natDegree=20 := original_Coble_opposite_marked_product_natDegree K
  have hU := original_Coble_manuscript_vector_row_degree K h p w v j
  have hj : j.val≤p := by omega
  unfold originalCobleManuscriptVectorFactoredRows
  have hPow : ((PNeg K)^((u₀-2*(j.val : ℤ)).toNat)).natDegree≤
      (u₀-2*(j.val : ℤ)).toNat*20 := Polynomial.natDegree_pow_le_of_le _ hP.le
  refine (Polynomial.natDegree_mul_le.trans (add_le_add hPow hU)).trans ?_
  by_cases hPos : 2*(j.val : ℤ)≤u₀
  · have hc : (((u₀-2*(j.val : ℤ)).toNat : ℕ) : ℤ)=u₀-2*(j.val : ℤ) := by omega
    have hm : min (6*w+38*j.val) (h+2*(p-j.val))≤6*w+38*j.val := min_le_left _ _
    omega
  · have hz : (u₀-2*(j.val : ℤ)).toNat=0 := by omega
    rw [hz,zero_mul,zero_add]
    exact min_le_right _ _

theorem original_Coble_manuscript_graph_kernel_maps_to_paired_space
    (h p t w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (v : OriginalGraphColumnIndex h p w → K)
    (hv : originalCobleManuscriptConstraintLinear K h p t w u₀ v=0) :
    originalCobleManuscriptGraphReconstruction K h p w u₀ v∈
      OriginalCoblePairedOppositeSpace K h p t w u₀ := by
  let G := originalCobleManuscriptGraphReconstruction K h p w u₀ v
  let rows := originalCobleManuscriptVectorFactoredRows K h p w u₀ v
  have hG : G=originalGraphExpandedPolynomial K p rows :=
    original_Coble_manuscript_vector_reconstruction_as_rows K h p w u₀ v
  have hD : originalGraphDegreeRowsLinear K h p G=0 := by
    funext a
    exact congrFun hv (Sum.inl a : OriginalCobleManuscriptRowIndex h p t)
  have hB : G∈coefficientBox K h p := by
    rw [hG] at hD ⊢
    exact original_graph_degree_rows_complete_of_prebounds K h p _
      (original_graph_expanded_outer_degree K p rows)
      (original_graph_expanded_inner_degree K h p rows
        (original_Coble_manuscript_vector_factored_row_degree K h p w u₀ hNum v)) hD
  have hW : ∀ i : ActualE0BranchIndex, (branchParameter K)^u₀.toNat ∣
      branchSeriesMap K (-originalCobleEulerAllBranchParameter K i) G := by
    intro i
    rw [hG]
    apply original_branch_series_weight_of_graph_row_orders K _ p u₀.toNat rows
    intro j
    have hP : Polynomial.X-Polynomial.C (-originalCobleEulerAllBranchParameter K i) ∣ PNeg K := by
      have hEq : (∏ j : ActualE0BranchIndex,
          (Polynomial.X-Polynomial.C (-originalCobleEulerAllBranchParameter K j))) = PNeg K :=
        original_Coble_opposite_marked_product K
      rw [←hEq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have he : u₀.toNat-2*j.val=(u₀-2*(j.val : ℤ)).toNat := by omega
    rw [he]
    exact (pow_dvd_pow_of_dvd hP _).trans ⟨originalCobleManuscriptVectorRows K h p w v j,rfl⟩
  have hP : originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀ G=0 := by
    funext a
    exact congrFun hv (Sum.inr a : OriginalCobleManuscriptRowIndex h p t)
  exact ⟨⟨hB,hW⟩,LinearMap.mem_ker.mpr hP⟩

theorem original_Coble_manuscript_graph_kernel_finrank_eq_paired (h p t w : ℕ) (u₀ : ℤ)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ)) :
    Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀)) =
      Module.finrank K (OriginalCoblePairedOppositeSpace K h p t w u₀) := by
  let L := originalCobleManuscriptGraphReconstruction K h p w u₀
  let M := originalCobleManuscriptConstraintLinear K h p t w u₀
  let S := OriginalCoblePairedOppositeSpace K h p t w u₀
  let T : LinearMap.ker M →ₗ[K] S :=
    (L.comp (LinearMap.ker M).subtype).codRestrict S (fun v =>
      original_Coble_manuscript_graph_kernel_maps_to_paired_space K h p t w u₀ hNum v.val
        (LinearMap.mem_ker.mp v.property))
  have hInj : Function.Injective T := by
    intro x y he
    apply Subtype.ext
    exact original_Coble_manuscript_graph_reconstruction_injective K h p w u₀
      (congrArg Subtype.val he)
  let D := weightedPolynomialSubspace K
    (fun i : ActualE0BranchIndex => -originalCobleEulerAllBranchParameter K i) h p u₀.toNat
  let hD : FiniteDimensional K (↥D) := weightedPolynomialSubspace_finite K
    (fun i : ActualE0BranchIndex => -originalCobleEulerAllBranchParameter K i) h p u₀.toNat
  let hSD : S≤D := inf_le_left
  let inc : S →ₗ[K] D := Submodule.inclusion hSD
  have hInc : Function.Injective inc := Submodule.inclusion_injective hSD
  let _ : FiniteDimensional K (↥S) :=
    @FiniteDimensional.of_injective K (↥S) _ _ _ (↥D) _ _ inc hInc hD
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (f:=T) hInj)
    (original_Coble_paired_opposite_finrank_le_manuscript_matrix_nullity K h p t w u₀ hNum)

end EPIPaperISexticProj.E0AlgebraicSpecialization
