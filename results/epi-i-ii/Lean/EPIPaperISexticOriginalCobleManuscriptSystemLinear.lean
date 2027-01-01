import EPIPaperISexticOriginalCobleManuscriptPolynomialLinear
import EPIPaperISexticOriginalCobleOppositeMatchingPairRowsLinear
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The printed system of (13.2)-(13.3) is one actual linear map on
the literal signed graph columns. First remove the overflows of the
base-variable degree; then impose all original paired J rows. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleWeightedPolynomialSubspace EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
abbrev OriginalCobleDegreeOverflowIndex (p : ℕ) :=
  Σ i : Fin (p+1), Fin (2*(p-i.val))
abbrev OriginalCobleSystemRowIndex (h p t : ℕ) :=
  OriginalCobleDegreeOverflowIndex p ⊕ OriginalCobleOppositePairRowIndex h t

def originalCobleDegreeOverflowRows (h p w : ℕ) (u₀ : ℤ) :
    (OriginalGraphColumnIndex h p w → K) →ₗ[K] (OriginalCobleDegreeOverflowIndex p → K) :=
  LinearMap.pi fun j =>
    ((Polynomial.lcoeff K j.1.val).comp (bivariateBaseCoefficientLinear K p (h+1+j.2.val))).comp
      (originalCobleManuscriptPolynomialLinear K h p w u₀)

theorem original_Coble_degree_overflow_row_readback (h p w : ℕ) (u₀ : ℤ)
    (c : OriginalGraphColumnIndex h p w → K) (j : OriginalCobleDegreeOverflowIndex p) :
    originalCobleDegreeOverflowRows K h p w u₀ c j =
      ((originalCobleManuscriptPolynomialLinear K h p w u₀ c).coeff j.1.val).coeff
        (h+1+j.2.val) :=
  bivariate_base_coefficient_read K (originalCobleManuscriptPolynomialLinear K h p w u₀ c)
    p (h+1+j.2.val) j.1.val (Nat.lt_succ_iff.mp j.1.isLt)

def originalCobleManuscriptSystemLinear (h p t w : ℕ) (u₀ : ℤ)
    (φ : ActualE0BranchIndex → K) :
    (OriginalGraphColumnIndex h p w → K) →ₗ[K] (OriginalCobleSystemRowIndex h p t → K) :=
  LinearMap.pi fun j => match j with
    | Sum.inl i => (LinearMap.proj i).comp (originalCobleDegreeOverflowRows K h p w u₀)
    | Sum.inr i => (LinearMap.proj i).comp ((originalCobleOppositePairRowsLinear K h p t w u₀ φ).comp
        (originalCobleManuscriptPolynomialLinear K h p w u₀))

def originalCobleManuscriptSystemMatrix (h p t w : ℕ) (u₀ : ℤ)
    (φ : ActualE0BranchIndex → K) :
    Matrix (OriginalCobleSystemRowIndex h p t) (OriginalGraphColumnIndex h p w) K :=
  (originalCobleManuscriptSystemLinear K h p t w u₀ φ).toMatrix'

theorem original_Coble_manuscript_system_matrix_apply (h p t w : ℕ) (u₀ : ℤ)
    (φ : ActualE0BranchIndex → K) (c : OriginalGraphColumnIndex h p w → K) :
    (originalCobleManuscriptSystemMatrix K h p t w u₀ φ).mulVec c =
      originalCobleManuscriptSystemLinear K h p t w u₀ φ c :=
  LinearMap.toMatrix'_mulVec _ _

theorem original_Coble_manuscript_system_zero_of_actual_degree_and_matching
    (h p t w : ℕ) (u₀ : ℤ) (φ : ActualE0BranchIndex → K)
    (c : OriginalGraphColumnIndex h p w → K)
    (hDegree : ∀ k, ((originalCobleManuscriptPolynomialLinear K h p w u₀ c).coeff k).natDegree ≤ h)
    (hMatch : (originalCobleManuscriptPolynomialLinear K h p w u₀ c) ∈
      (originalCobleOppositePairRowsLinear K h p t w u₀ φ).ker) :
    c ∈ (originalCobleManuscriptSystemLinear K h p t w u₀ φ).ker := by
  rw [LinearMap.mem_ker]
  funext j
  cases j with
  | inl i =>
    change originalCobleDegreeOverflowRows K h p w u₀ c i = 0
    rw [original_Coble_degree_overflow_row_readback]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hDegree i.1.val).trans_lt (by omega))
  | inr i =>
    change originalCobleOppositePairRowsLinear K h p t w u₀ φ
      (originalCobleManuscriptPolynomialLinear K h p w u₀ c) i = 0
    exact congrFun (LinearMap.mem_ker.mp hMatch) i

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
