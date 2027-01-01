import EPICobleHomogeneousBinaryCoefficientBasis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators

/-! Reading an ordinary coefficient of a homogeneous binary form
after the actual substitution (X₀,X₁)=(1,X). No fraction-field choice
or nonzero polynomial is needed. -/
noncomputable section
namespace EPI.CobleOppositeRuling
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable {L : Type u} [Field L]

theorem binary_dehom_coeff_exact (h : ℕ) (F : BinaryForm L h) (j : Fin (h+1)) :
    (MvPolynomial.eval₂Hom Polynomial.C (Fin.cases (1 : L[X]) (fun _ => Polynomial.X)) F.val).coeff
      (h-j.val) = F.val.coeff (binaryCoeffExponent h j) := by
  let E : MvPolynomial (Fin 2) L →+* L[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (Fin.cases 1 (fun _ => Polynomial.X))
  let v (i : Fin (h+1)) := F.val.coeff (binaryCoeffExponent h i)
  have hE₀ : E (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have hE₁ : E (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
  have hEC (x : L) : E (MvPolynomial.C x) = Polynomial.C x := MvPolynomial.eval₂Hom_C _ _ _
  have hE : E F.val = ∑ i : Fin (h+1), Polynomial.C (v i)*Polynomial.X^(h-i.val) := by
    rw [binaryForm_eq_sum_its_monomials h F,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [binary_monomial_eq_two_powers]
    simp only [map_mul,map_pow,hE₀,hE₁,hEC,one_pow,mul_one,v]
  change (E F.val).coeff (h-j.val) = v j
  rw [hE,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro i _ hi
    have hne : h-j.val ≠ h-i.val := by
      intro he
      apply hi
      apply Fin.ext
      have hi' : i.val ≤ h := Nat.lt_succ_iff.mp i.isLt
      have hj' : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
      omega
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right hne,mul_zero]

theorem binaryForm_eq_of_all_array_coefficients (h : ℕ) (F G : BinaryForm L h)
    (hC : ∀ j : Fin (h+1), F.val.coeff (binaryCoeffExponent h j) =
      G.val.coeff (binaryCoeffExponent h j)) :
    F = G := by
  apply Subtype.ext
  calc
    F.val = ∑ j : Fin (h+1), MvPolynomial.monomial (binaryCoeffExponent h j)
      (F.val.coeff (binaryCoeffExponent h j)) := binaryForm_eq_sum_its_monomials h F
    _ = ∑ j : Fin (h+1), MvPolynomial.monomial (binaryCoeffExponent h j)
      (G.val.coeff (binaryCoeffExponent h j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hC]
    _ = G.val := (binaryForm_eq_sum_its_monomials h G).symm

end EPI.CobleOppositeRuling
