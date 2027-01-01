import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-! Top coefficients of polynomial determinants with integral row
and column weights. A column degree bound below the weight of a row
automatically forces that entry to vanish. -/
namespace EPIShared.BinaryFlag
noncomputable section
open Matrix Polynomial
set_option autoImplicit false
variable {K I : Type*} [Field K] [DecidableEq I]

theorem top_prod (s : Finset I) (p : I → K[X]) (d : I → ℕ)
    (h : ∀ i, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i)
        ((natDegree_prod_le s p).trans (Finset.sum_le_sum fun j _ => h j)), ih]

variable [Fintype I]

theorem top_det (A : Matrix I I K[X]) (d : I → ℕ) (h : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j ∧
    A.det.coeff (∑ j, d j) = (Matrix.of fun i j => (A i j).coeff (d j)).det := by
  constructor
  · rw [det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    apply (natDegree_smul_le _ _).trans
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)
  · rw [det_apply, finsetSum_coeff, det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, top_prod _ _ d (fun i => h (σ i) i)]
    rfl

def peak (p : K[X]) (d : ℕ) (b : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = b

theorem weighted_det (A : Matrix I I K[X]) (w d : I → ℕ) (B : Matrix I I K)
    (h : ∀ i j, peak (X ^ w i * A i j) (d j) (B i j)) (hb : B.det ≠ 0) :
    A.det ≠ 0 ∧ (∑ i, w i) + A.det.natDegree = ∑ j, d j ∧
      A.det.leadingCoeff = B.det := by
  let D := Matrix.of fun i j => X ^ w i * A i j
  have f : D.det = X ^ (∑ i, w i) * A.det := by
    unfold D
    rw [det_mul_column (fun i => X ^ w i) A, Finset.prod_pow_eq_pow_sum]
  have e : (Matrix.of fun i j => (D i j).coeff (d j)) = B := by
    ext i j
    exact (h i j).2
  have ⟨l,c⟩ := top_det D d fun i j => (h i j).1
  rw [e] at c
  have ne : D.det.coeff (∑ j, d j) ≠ 0 := c ▸ hb
  have exactD := l.antisymm (le_natDegree_of_ne_zero ne)
  have non : A.det ≠ 0 := by
    intro a
    simp [f, a] at ne
  refine ⟨non, ?_, ?_⟩
  · rw [f, natDegree_mul (pow_ne_zero _ X_ne_zero) non, natDegree_X_pow] at exactD
    exact exactD
  · rw [← exactD, coeff_natDegree, f, leadingCoeff_mul, leadingCoeff_X_pow, one_mul] at c
    exact c

end
end EPIShared.BinaryFlag
