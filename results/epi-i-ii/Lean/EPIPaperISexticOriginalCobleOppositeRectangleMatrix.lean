import EPIPaperISexticOriginalCobleOppositeRectangleWeights
import EPIPaperISexticOriginalCobleManuscriptMatrixNullity
import EPIPaperISexticOriginalCobleManuscriptGraphKernelReverse

/-! Exact ordinary monomial rectangle matrix for the same original
opposite weighted and normalized pair equations. Compare its
kernel with the literal §13.2 graph matrix kernel. No rank
computation and no arbitrary coefficient representative. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial Matrix
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleRectangleRowIndex (h p t u : ℕ) :=
  OriginalCobleRectangleWeightIndex p u ⊕ OriginalCobleManuscriptPairRowIndex h t

def originalCobleRectangleRowsLinear (h p t w : ℕ) (u₀ : ℤ) :
    WChartRing K →ₗ[K] (OriginalCobleRectangleRowIndex h p t u₀.toNat → K) :=
  LinearMap.pi (fun r => match r with
    | .inl a => (LinearMap.proj a).comp (originalCobleRectangleWeightRowsLinear K p u₀.toNat)
    | .inr a => (LinearMap.proj a).comp (originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀))

def originalCobleRectangleConstraintLinear (h p t w : ℕ) (u₀ : ℤ) :
    (Grid h p → K) →ₗ[K] (OriginalCobleRectangleRowIndex h p t u₀.toNat → K) :=
  (originalCobleRectangleRowsLinear K h p t w u₀).comp
    ((coefficientBox K h p).subtype.comp (coefficientBoxLinearEquiv K h p).symm.toLinearMap)

def originalCobleRectangleConstraintMatrix (h p t w : ℕ) (u₀ : ℤ) :
    Matrix (OriginalCobleRectangleRowIndex h p t u₀.toNat) (Grid h p) K :=
  (originalCobleRectangleConstraintLinear K h p t w u₀).toMatrix'

theorem original_Coble_rectangle_rows_zero_iff_paired (h p t w : ℕ) (u₀ : ℤ)
    (G : WChartRing K) (hB : G∈coefficientBox K h p) :
    originalCobleRectangleRowsLinear K h p t w u₀ G=0 ↔
      G∈OriginalCoblePairedOppositeSpace K h p t w u₀ := by
  have hP := (mem_coefficientBox_iff_degree_bounds K h p G).mp hB
  constructor
  · intro hR
    have hW : originalCobleRectangleWeightRowsLinear K p u₀.toNat G=0 := by
      funext r
      exact congrFun hR (Sum.inl r : OriginalCobleRectangleRowIndex h p t u₀.toNat)
    have hPair : originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀ G=0 := by
      funext r
      exact congrFun hR (Sum.inr r : OriginalCobleRectangleRowIndex h p t u₀.toNat)
    exact ⟨⟨hB,(original_Coble_rectangle_weight_rows_zero_iff K p u₀.toNat G hP.1).mp hW⟩,
      LinearMap.mem_ker.mpr hPair⟩
  · intro hS
    have hW := (original_Coble_rectangle_weight_rows_zero_iff K p u₀.toNat G hP.1).mpr hS.1.2
    have hPair := LinearMap.mem_ker.mp hS.2
    funext r
    cases r with
    | inl a => exact congrFun hW a
    | inr a => exact congrFun hPair a

def originalCobleRectangleKernelEquiv (h p t w : ℕ) (u₀ : ℤ) :
    OriginalCoblePairedOppositeSpace K h p t w u₀ ≃ₗ[K]
      LinearMap.ker (originalCobleRectangleConstraintLinear K h p t w u₀) := by
  let S := OriginalCoblePairedOppositeSpace K h p t w u₀
  let B := coefficientBox K h p
  let E := coefficientBoxLinearEquiv K h p
  let C := originalCobleRectangleConstraintLinear K h p t w u₀
  let i : S →ₗ[K] B := Submodule.inclusion (show S≤B from fun _ hS => hS.1.1)
  let L := E.toLinearMap.comp i
  have hL (x : S) : L x∈LinearMap.ker C := by
    apply LinearMap.mem_ker.mpr
    have hVal : (E.symm (L x)).val=x.val :=
      congrArg Subtype.val (E.symm_apply_apply (i x))
    change originalCobleRectangleRowsLinear K h p t w u₀ (E.symm (L x)).val=0
    rw [hVal]
    exact (original_Coble_rectangle_rows_zero_iff_paired K h p t w u₀ x.val x.property.1.1).mpr x.property
  let F := L.codRestrict (LinearMap.ker C) hL
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · intro x y he
    have h : E (i x) = E (i y) := congrArg (fun v : LinearMap.ker C => v.val) he
    exact Subtype.ext (congrArg (fun v : B => v.val) (E.injective h))
  · intro y
    let G := E.symm y.val
    have hy : C y.val=0 := LinearMap.mem_ker.mp y.property
    change originalCobleRectangleRowsLinear K h p t w u₀ G.val=0 at hy
    have hG : G.val∈S := (original_Coble_rectangle_rows_zero_iff_paired K h p t w u₀ G.val G.property).mp hy
    refine ⟨⟨G.val,hG⟩,Subtype.ext ?_⟩
    exact E.apply_symm_apply y.val

theorem original_Coble_rectangle_kernel_finrank_eq_graph (h p t w : ℕ) (u₀ : ℤ)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ)) :
    Module.finrank K (LinearMap.ker (originalCobleRectangleConstraintLinear K h p t w u₀)) =
      Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀)) :=
  (originalCobleRectangleKernelEquiv K h p t w u₀).finrank_eq.symm.trans
    (original_Coble_manuscript_graph_kernel_finrank_eq_paired K h p t w u₀ hNum).symm

theorem original_Coble_rectangle_matrix_nullity_eq_graph_nullity (h p t w : ℕ) (u₀ : ℤ)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ)) :
    Fintype.card (Grid h p)-(originalCobleRectangleConstraintMatrix K h p t w u₀).rank =
      Fintype.card (OriginalGraphColumnIndex h p w)-
        (originalCobleManuscriptConstraintMatrix K h p t w u₀).rank := by
  have hEq : (originalCobleRectangleConstraintMatrix K h p t w u₀).rank+
      Module.finrank K (LinearMap.ker (originalCobleRectangleConstraintLinear K h p t w u₀)) =
        Fintype.card (Grid h p) := by
    rw [←Matrix.finrank_range_mulVecLin,originalCobleRectangleConstraintMatrix,
      LinearMap.mulVecLin_toMatrix',LinearMap.finrank_range_add_finrank_ker,Module.finrank_fintype_fun_eq_card]
  rw [←original_Coble_manuscript_matrix_nullity_of_rank K h p t w u₀,
    ←original_Coble_rectangle_kernel_finrank_eq_graph K h p t w u₀ hNum]
  omega

end EPIPaperISexticProj.E0AlgebraicSpecialization
