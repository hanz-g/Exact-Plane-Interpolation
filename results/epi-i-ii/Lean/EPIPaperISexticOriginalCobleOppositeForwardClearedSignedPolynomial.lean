import EPIPaperISexticOriginalCobleOppositeForwardPolynomial

/-! Clear the exact signed determinant powers in (13.5) in the true polynomial
ring. This uses equality of the two original binary forms over K(z),
not an independently postulated equality after passing to a branch.
For negative u the exact power on the numerator side is [−u]₊. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := RatFunc K
private abbrev into := algebraMap (Polynomial K) (L K)
private abbrev E := originalOppositeBinaryDehom K
private abbrev H (F : WChartRing K) (h q : ℕ) := originalCobleWPolynomialBinaryForm K F h q

theorem original_Coble_opposite_forward_cleared_polynomial_signed
    (F G : WChartRing K) (h q p : ℕ) (u₀ : ℤ)
    (hTransform : originalCobleOppositeFractionTransform K h u₀ (H K G h p) = H K F h q) :
    Polynomial.C ((originalCobleOppositeP2 K)^u₀.toNat)*originalCobleWTransposedPolynomial K F h q =
      Polynomial.C ((originalCobleOppositeP2 K)^(-u₀).toNat)*originalCobleOppositeForwardNumerator K G h p := by
  let D := originalCobleOppositeP2Fraction K
  let T := rulingChange
    (originalCobleOppositeEvenFraction K) (originalCobleOppositeOddFraction K)
    (originalCobleOppositeZ K*originalCobleOppositeOddFraction K) (originalCobleOppositeEvenFraction K)
  have hT := originalCobleOppositeFractionTransform_literal K h u₀ (H K G h p)
  rw [hTransform] at hT
  have h' := congrArg (E K) hT
  change E K (H K F h q).val = E K (D^(-u₀) • T (H K G h p).val) at h'
  rw [MvPolynomial.smul_eq_C_mul,map_mul,show E K (MvPolynomial.C (D^(-u₀))) =
    Polynomial.C (D^(-u₀)) from MvPolynomial.eval₂Hom_C _ _ _] at h'
  rw [← original_Coble_W_transposed_polynomial_dehom K F h q] at h'
  have hN := original_Coble_W_forward_polynomial_dehom K G h p
  change Polynomial.map (into K) (originalCobleOppositeForwardNumerator K G h p) =
    E K (T (H K G h p).val) at hN
  rw [← hN] at h'
  have hD : D ≠ 0 := originalCobleOppositeP2Fraction_ne_zero K
  have hPow : D^u₀.toNat * D^(-u₀) = D^(-u₀).toNat := by
    calc
      _ = D^((u₀.toNat : ℤ)+(-u₀)) := by rw [zpow_add₀ hD,zpow_natCast]
      _ = _ := by rw [show (u₀.toNat : ℤ)+(-u₀)=(((-u₀).toNat : ℕ) : ℤ) by omega,zpow_natCast]
  apply Polynomial.map_injective (into K) (RatFunc.algebraMap_injective K)
  have hLeft : Polynomial.map (into K) (Polynomial.C ((originalCobleOppositeP2 K)^u₀.toNat)) =
      Polynomial.C (D^u₀.toNat) :=
    (Polynomial.map_C (a := (originalCobleOppositeP2 K)^u₀.toNat) (into K)).trans
      (congrArg Polynomial.C (map_pow (into K) (originalCobleOppositeP2 K) u₀.toNat))
  have hRight : Polynomial.map (into K) (Polynomial.C ((originalCobleOppositeP2 K)^(-u₀).toNat)) =
      Polynomial.C (D^(-u₀).toNat) :=
    (Polynomial.map_C (a := (originalCobleOppositeP2 K)^(-u₀).toNat) (into K)).trans
      (congrArg Polynomial.C (map_pow (into K) (originalCobleOppositeP2 K) (-u₀).toNat))
  simp only [Polynomial.map_mul,hLeft,hRight]
  rw [h',← mul_assoc,← Polynomial.C_mul,hPow]

end EPIPaperISexticProj.E0AlgebraicSpecialization
