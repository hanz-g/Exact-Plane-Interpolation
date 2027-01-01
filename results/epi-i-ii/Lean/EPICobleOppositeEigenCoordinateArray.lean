import EPICobleHomogeneousBinaryCoefficientBasis
import EPICobleOppositeEigenCoordinateInverse

/-! Every actual homogeneous form has an explicit fractional local
coefficient array in the two opposite eigen-coordinates. The coefficients
are extracted from the inverse linear substitution on the same form. -/
noncomputable section
namespace EPI.CobleOppositeRuling
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable {L : Type u} [Field L]

def oppositeEigenCoordinateCoefficients (h : ℕ) (ψ : L) (p : BinaryForm L h)
    (j : Fin (h+1)) : L :=
  (eigenCoordinateExtract ψ p.val).coeff (binaryCoeffExponent h j)

theorem binaryForm_eq_its_oppositeEigenCoordinateArray
    (h : ℕ) (ψ : L) (h₂ : (2:L) ≠ 0) (hψ : ψ ≠ 0) (p : BinaryForm L h) :
    p.val = ∑ j : Fin (h+1), C (oppositeEigenCoordinateCoefficients h ψ p j) *
      (X 1-C ψ*X 0)^j.val * (X 1+C ψ*X 0)^(h-j.val) := by
  let F := eigenCoordinateInsert ψ
  let q := homogeneousRulingChange h (-(2*ψ)⁻¹) (2*ψ)⁻¹ (2:L)⁻¹ (2:L)⁻¹ p
  have hF : F q.val = p.val :=
    congrArg (fun e : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L => e p.val)
      (eigenCoordinate_insert_extract ψ h₂ hψ)
  calc
    p.val = F q.val := hF.symm
    _ = F (∑ j : Fin (h+1), monomial (binaryCoeffExponent h j)
        (q.val.coeff (binaryCoeffExponent h j))) :=
      congrArg F (binaryForm_eq_sum_its_monomials h q)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [binary_monomial_eq_two_powers,map_mul,map_mul,map_pow,map_pow]
      (rw [show F (C (q.val.coeff (binaryCoeffExponent h j))) =
          C (q.val.coeff (binaryCoeffExponent h j)) from F.commutes _,
        show F (X 0) = X 1-C ψ*X 0 from eigenCoordinateInsert_X_zero ψ,
        show F (X 1) = X 1+C ψ*X 0 from eigenCoordinateInsert_X_one ψ]; rfl)

end EPI.CobleOppositeRuling
