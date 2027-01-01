import EPIPaperISexticOriginalCobleOppositeFractionTransform
import Lean.Elab.Tactic.Omega

/-! The actual inverse of formula (13.5) over RatFunc K has
denominator P₂^t, not merely some rational denominator. This exact
global denominator makes testing regularity at the twenty original
determinant fibres sufficient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev x := originalCobleOppositeP2Fraction K
private abbrev adj (h : ℕ) :=
  homogeneousRulingChange h (originalCobleOppositeEvenFraction K) (-originalCobleOppositeOddFraction K)
    (-(originalCobleOppositeZ K*originalCobleOppositeOddFraction K)) (originalCobleOppositeEvenFraction K)

theorem original_coble_opposite_inverse_has_exact_P2_denominator
    (h t : ℕ) (u₀ : ℤ) (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (F : BinaryForm (RatFunc K) h) :
    (originalCobleOppositeFractionTransform K h u₀).symm F =
      (x K)^(-(t : ℤ)) • adj K h F := by
  let P := x K
  let T := originalCobleOppositeFractionTransform K h u₀
  let a := originalCobleOppositeEvenFraction K
  let b := originalCobleOppositeOddFraction K
  let z := originalCobleOppositeZ K
  have hP : P ≠ 0 := originalCobleOppositeP2Fraction_ne_zero K
  have hDet : oppositeDet z a b = P^2 := originalCobleOppositeFraction_determinant K
  have hPow : (P^2)^h = P^(2*(h : ℤ)) := by
    rw [← pow_mul,← zpow_natCast P (2*h)]
    congr 1
  have hScalar : (P^(-u₀)*P^(-(t : ℤ)))*(P^2)^h = 1 := by
    rw [hPow,← zpow_add₀ hP,← zpow_add₀ hP,
      show -u₀ + -(t : ℤ) + 2*(h : ℤ) = 0 by omega,zpow_zero]
  apply T.injective
  rw [LinearEquiv.apply_symm_apply]
  change F = P^(-u₀) • homogeneousRulingChange h a b (z*b) a
      (P^(-(t : ℤ)) • homogeneousRulingChange h a (-b) (-(z*b)) a F)
  rw [map_smul,homogeneous_opposite_apply_adjugate,hDet,smul_smul,smul_smul,hScalar,one_smul]

end EPIPaperISexticProj.E0AlgebraicSpecialization
