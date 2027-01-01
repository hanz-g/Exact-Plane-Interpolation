import EPICobleOppositeHomogeneousRuling
import EPIPaperISexticOriginalCobleOppositeParity
import Mathlib.FieldTheory.RatFunc.Basic

/-! The literal generic z-fibre transformation (13.5) over RatFunc K.
The same original P₂, A and B₁ occur, and the inverse is verified by the
adjugate. This does not claim local regularity across determinant fibres. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPI.CobleOppositeRuling
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev into : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)

abbrev originalCobleOppositeZ : RatFunc K := into K Polynomial.X
abbrev originalCobleOppositeEvenFraction : RatFunc K := into K (originalCobleOppositeEven K)
abbrev originalCobleOppositeOddFraction : RatFunc K := into K (originalCobleOppositeOdd K)
abbrev originalCobleOppositeP2Fraction : RatFunc K := into K (originalCobleOppositeP2 K)

theorem originalCobleOppositeP2Fraction_ne_zero : originalCobleOppositeP2Fraction K ≠ 0 :=
  fun e => originalCobleOppositeP2_ne_zero K
    ((RatFunc.algebraMap_injective K) (e.trans (map_zero (into K)).symm))

theorem originalCobleOppositeFraction_determinant :
    oppositeDet (originalCobleOppositeZ K) (originalCobleOppositeEvenFraction K)
      (originalCobleOppositeOddFraction K) = (originalCobleOppositeP2Fraction K)^2 := by
  unfold oppositeDet
  exact (show (into K (originalCobleOppositeEven K))^2 -
    into K Polynomial.X * (into K (originalCobleOppositeOdd K))^2 =
      (into K (originalCobleOppositeP2 K))^2 from by
    simpa only [map_sub,map_mul,map_pow] using
      congrArg (into K) (originalCobleOpposite_determinant K))

private theorem originalOppositeDet_ne_zero :
    oppositeDet (originalCobleOppositeZ K) (originalCobleOppositeEvenFraction K)
      (originalCobleOppositeOddFraction K) ≠ 0 :=
  (originalCobleOppositeFraction_determinant K).symm ▸
    pow_ne_zero 2 (originalCobleOppositeP2Fraction_ne_zero K)

def originalCobleOppositeFractionTransform (h : ℕ) (u₀ : ℤ) :
    BinaryForm (RatFunc K) h ≃ₗ[RatFunc K] BinaryForm (RatFunc K) h :=
  homogeneousOppositeTransform h (originalCobleOppositeZ K) (originalCobleOppositeEvenFraction K)
    (originalCobleOppositeOddFraction K) ((originalCobleOppositeP2Fraction K)^(-u₀))
    (originalOppositeDet_ne_zero K)
    (zpow_ne_zero _ (originalCobleOppositeP2Fraction_ne_zero K))

theorem originalCobleOppositeFractionTransform_literal (h : ℕ) (u₀ : ℤ)
    (F : BinaryForm (RatFunc K) h) :
    (originalCobleOppositeFractionTransform K h u₀ F).val =
      (originalCobleOppositeP2Fraction K)^(-u₀) • MvPolynomial.aeval
        (rulingRows (originalCobleOppositeEvenFraction K) (originalCobleOppositeOddFraction K)
          (originalCobleOppositeZ K * originalCobleOppositeOddFraction K)
          (originalCobleOppositeEvenFraction K)) F.val :=
  homogeneousOppositeTransform_apply _ _ _ _ _ _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
