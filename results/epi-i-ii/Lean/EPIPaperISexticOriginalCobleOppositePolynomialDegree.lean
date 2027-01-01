import EPIPaperISexticOriginalCobleOppositeParity
import Mathlib.Algebra.Polynomial.Degree.Support
import Lean.Elab.Tactic.Omega

/-! Exact degrees of the two genuine determinant polynomials and
upper degrees of the three entries A,B₁,zB₁ of the original (13.5)
change of ruling, not a generic unlabelled determinant. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_P20_natDegree :
    (originalCobleEulerAllBranchPolynomial K).natDegree = 20 := by
  unfold originalCobleEulerAllBranchPolynomial
  rw [Polynomial.natDegree_prod (s := Finset.univ) (f := fun i : ActualE0BranchIndex =>
    Polynomial.X - Polynomial.C (originalCobleEulerAllBranchParameter K i)) (fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
  decide

theorem original_Coble_P2_natDegree :
    (originalCobleOppositeP2 K).natDegree = 20 := by
  unfold originalCobleOppositeP2
  rw [Polynomial.natDegree_prod (s := Finset.univ) (f := fun i : ActualE0BranchIndex =>
    Polynomial.X - Polynomial.C ((originalCobleEulerAllBranchParameter K i)^2)) (fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
  decide

theorem original_Coble_opposite_even_degree_le :
    (originalCobleOppositeEven K).natDegree ≤ 20 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [originalCobleOppositeEven,Polynomial.coeff_contract (by decide : (2:ℕ) ≠ 0)]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_pow,original_Coble_P20_natDegree]
  omega

theorem original_Coble_opposite_odd_degree_le :
    (originalCobleOppositeOdd K).natDegree ≤ 19 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [originalCobleOppositeOdd,Polynomial.coeff_contract (by decide : (2:ℕ) ≠ 0),Polynomial.coeff_divX]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_pow,original_Coble_P20_natDegree]
  omega

theorem original_Coble_opposite_z_odd_degree_le :
    (Polynomial.X * originalCobleOppositeOdd K).natDegree ≤ 20 :=
  Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_X]
    have h := original_Coble_opposite_odd_degree_le K
    omega)

end EPIPaperISexticProj.E0AlgebraicSpecialization
