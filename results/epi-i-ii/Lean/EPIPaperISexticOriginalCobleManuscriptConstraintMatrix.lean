import EPIPaperISexticOriginalCobleManuscriptGraphReconstruction
import EPICobleOriginalManuscriptDegreeRows
import EPIPaperISexticOriginalCobleOppositeManuscriptPairRowsLinear
import Mathlib.Data.Matrix.Mul

/-! The exact original finite §13.2/13.4 constraint matrix:
literal graph columns, high X-degree rows, and normalized paired
J rows. Every opposite weighted polynomial obeying the paired
equations is in the image of the kernel of this very matrix.
No maximal-rank assertion is made. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleManuscriptRowIndex (h p t : ℕ) :=
  OriginalGraphDegreeRowIndex p ⊕ OriginalCobleManuscriptPairRowIndex h t

def originalCobleManuscriptRowsLinear (h p t w : ℕ) (u₀ : ℤ) :
    WChartRing K →ₗ[K] (OriginalCobleManuscriptRowIndex h p t → K) :=
  LinearMap.pi (fun r => match r with
    | .inl a => (LinearMap.proj a).comp (originalGraphDegreeRowsLinear K h p)
    | .inr a => (LinearMap.proj a).comp (originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀))

def originalCobleManuscriptConstraintLinear (h p t w : ℕ) (u₀ : ℤ) :
    (OriginalGraphColumnIndex h p w → K) →ₗ[K] (OriginalCobleManuscriptRowIndex h p t → K) :=
  (originalCobleManuscriptRowsLinear K h p t w u₀).comp
    (originalCobleManuscriptGraphReconstruction K h p w u₀)

def originalCobleManuscriptConstraintMatrix (h p t w : ℕ) (u₀ : ℤ) :
    Matrix (OriginalCobleManuscriptRowIndex h p t) (OriginalGraphColumnIndex h p w) K :=
  fun r a => originalCobleManuscriptRowsLinear K h p t w u₀
    (originalCobleManuscriptGraphColumn K h p w u₀ a) r

theorem original_Coble_manuscript_constraint_matrix_mulVec
    (h p t w : ℕ) (u₀ : ℤ) (v : OriginalGraphColumnIndex h p w → K) :
    (originalCobleManuscriptConstraintMatrix K h p t w u₀).mulVec v =
      originalCobleManuscriptConstraintLinear K h p t w u₀ v := by
  funext r
  change (∑ a : OriginalGraphColumnIndex h p w,
    originalCobleManuscriptRowsLinear K h p t w u₀
      (originalCobleManuscriptGraphColumn K h p w u₀ a) r * v a) =
    originalCobleManuscriptRowsLinear K h p t w u₀
      (originalCobleManuscriptGraphReconstruction K h p w u₀ v) r
  rw [original_Coble_manuscript_graph_reconstruction_readback,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem original_Coble_manuscript_constraint_row_count (h p t : ℕ) :
    Fintype.card (OriginalCobleManuscriptRowIndex h p t) =
      p*(p+1)+10*(min h (t/2)+1) := by
  rw [Fintype.card_sum,original_graph_degree_row_count,original_Coble_manuscript_pair_row_count]

abbrev OriginalCoblePairedOppositeSpace (h p t w : ℕ) (u₀ : ℤ) : Submodule K (WChartRing K) :=
  weightedPolynomialSubspace K (fun i : ActualE0BranchIndex =>
    -originalCobleEulerAllBranchParameter K i) h p u₀.toNat ⊓
    LinearMap.ker (originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀)

theorem original_Coble_manuscript_rows_zero_on_paired_opposite
    (h p t w : ℕ) (u₀ : ℤ) (G : WChartRing K)
    (hG : G ∈ OriginalCoblePairedOppositeSpace K h p t w u₀) :
    originalCobleManuscriptRowsLinear K h p t w u₀ G = 0 := by
  have hD := original_graph_degree_rows_zero_on_box K h p G hG.1.1
  have hP := LinearMap.mem_ker.mp hG.2
  funext r
  cases r with
  | inl a => exact congrFun hD a
  | inr a => exact congrFun hP a

theorem original_Coble_paired_opposite_finrank_le_manuscript_matrix_nullity
    (h p t w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ)) :
    Module.finrank K (OriginalCoblePairedOppositeSpace K h p t w u₀) ≤
      Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀)) := by
  let C := originalCobleManuscriptGraphReconstruction K h p w u₀
  let M := originalCobleManuscriptConstraintLinear K h p t w u₀
  let T := C.comp (LinearMap.ker M).subtype
  have hle : OriginalCoblePairedOppositeSpace K h p t w u₀ ≤ LinearMap.range T := by
    intro G hG
    obtain ⟨v,hv⟩ := original_Coble_opposite_weighted_space_has_actual_manuscript_columns
      K h p w u₀ hNum G hG.1
    have hM : M v = 0 := by
      change originalCobleManuscriptRowsLinear K h p t w u₀ (C v) = 0
      rw [show C v = G from hv]
      exact original_Coble_manuscript_rows_zero_on_paired_opposite K h p t w u₀ G hG
    let v' : LinearMap.ker M := ⟨v,LinearMap.mem_ker.mpr hM⟩
    exact ⟨v',hv⟩
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le T)

end EPIPaperISexticProj.E0AlgebraicSpecialization
