import EPICobleOppositeEigenCoefficientOrder
import EPIPaperISexticOriginalCobleOppositeP2LocalUniformizer
import EPIPaperISexticOriginalCobleOppositeLocalBranchFactors

/-! Literal coefficient cutoffs at all twenty ORIGINAL determinant
fibres after (13.5). Both coefficients live in Frac(K[[ζ]]); the proof
allows a pole before the order condition is imposed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleFractionalOrderTransfer EPI.CobleOppositeActualFormalSquareRoot
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OppositeLocalSeries := PowerSeries K
abbrev OppositeLocalFraction := FractionRing (OppositeLocalSeries K)
abbrev oppositeLocalInto : OppositeLocalSeries K →+* OppositeLocalFraction K :=
  algebraMap (OppositeLocalSeries K) (OppositeLocalFraction K)
abbrev oppositeLocalRoot (i : ActualE0BranchIndex) :=
  formalRoot (originalCobleEulerAllBranchParameter K i)
abbrev oppositeLocalDeterminantFactor (i : ActualE0BranchIndex) :=
  (originalCobleOppositeP2 K).eval₂ PowerSeries.C (originalCobleOppositeLocalZ K i)
abbrev oppositeLocalPositiveEigenroot (i : ActualE0BranchIndex) :=
  (originalCobleEulerAllBranchPolynomial K).eval₂ PowerSeries.C (oppositeLocalRoot K i)
abbrev oppositeLocalNegativeEigenroot (i : ActualE0BranchIndex) :=
  (originalCobleEulerAllBranchPolynomial K).eval₂ PowerSeries.C (-oppositeLocalRoot K i)

theorem original_coble_opposite_completed_coefficient_order
    (i : ActualE0BranchIndex) (h j t : ℕ) (hj : j ≤ h) (u₀ : ℤ)
    (ht : (t : ℤ) = 2*(h : ℤ)-u₀) (b d : OppositeLocalFraction K)
    (hbd : b = (oppositeLocalInto K (oppositeLocalDeterminantFactor K i))^(-u₀) *
      (oppositeLocalInto K (oppositeLocalNegativeEigenroot K i))^(2*j) *
      (oppositeLocalInto K (oppositeLocalPositiveEigenroot K i))^(2*(h-j)) * d) :
    FractionalAtLeast (oppositeLocalInto K) PowerSeries.X ((t : ℤ)-2*(j : ℤ)).toNat b ↔
      FractionalAtLeast (oppositeLocalInto K) PowerSeries.X (u₀-2*((h : ℤ)-(j : ℤ))).toNat d := by
  let φ := oppositeLocalInto K
  let ζ : PowerSeries K := PowerSeries.X
  have hζ : φ ζ ≠ 0 := fun hX => PowerSeries.X_ne_zero
    (IsFractionRing.injective (OppositeLocalSeries K) (OppositeLocalFraction K) (hX.trans (map_zero φ).symm))
  have he := originalCobleOppositeLocalP2Residual_isUnit K i
  obtain ⟨_,_,⟨r,hr,hr'⟩,hm⟩ := originalCobleOppositeLocalBranchFactors K i
  have ha : oppositeLocalDeterminantFactor K i = ζ*(he.unit : PowerSeries K) :=
    (originalCobleOppositeLocalP2_factor K i).trans
      (congrArg (fun z : PowerSeries K => ζ*z) he.unit_spec.symm)
  have hPlus : oppositeLocalPositiveEigenroot K i = ζ*(hr.unit : PowerSeries K) :=
    hr'.trans (congrArg (fun z : PowerSeries K => ζ*z) hr.unit_spec.symm)
  have hMinus : oppositeLocalNegativeEigenroot K i = (hm.unit : PowerSeries K) := hm.unit_spec.symm
  have hReal := fractionalAtLeast_iff_of_eigen_coefficient φ ζ
    (oppositeLocalDeterminantFactor K i) (oppositeLocalPositiveEigenroot K i)
    (oppositeLocalNegativeEigenroot K i) hζ he.unit hr.unit hm.unit ha hPlus hMinus
    (2*j) (2*(h-j)) u₀ b d hbd
  have hℤ : ((2*(h-j) : ℕ) : ℤ) = 2*((h : ℤ)-(j : ℤ)) := by omega
  have hOld : ((2*(h-j) : ℕ) : ℤ)-u₀ = (t : ℤ)-2*(j : ℤ) := by omega
  rw [hOld,hℤ] at hReal
  exact hReal

end EPIPaperISexticProj.E0AlgebraicSpecialization
