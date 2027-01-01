import EPIPaperISexticOriginalCobleFiveRectangleWeightCovariance
import EPIPaperISexticOriginalCobleRectangleShiftedPairEntries

/-! The two branches of a pair have one rotation weight. In Laurent
    form the shift by twice w is independent of the column and of k.
    The formula holds for negative as well as nonnegative u. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPI.ProductTwistCoefficientBox
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_five_shifted_weight {h p : ℕ} (a : Grid h p) (w : ℕ) (j : Fin 5) :
    (originalCobleFiveRotation K j)^(originalCobleRectangleShiftedWeight a w) =
      ((originalCobleFiveRotation K j)^(2*w))⁻¹ *
        (originalCobleFiveRotation K j)^(originalCobleRectangleUnshiftedCharacter a).val := by
  have he : originalCobleRectangleShiftedWeight a w =
      ((a.1.val + 2*a.2.val : ℕ) : ℤ) - ((2*w : ℕ) : ℤ) := by
    unfold originalCobleRectangleShiftedWeight
    push_cast
    ring
  rw [he, zpow_sub₀ (original_Coble_five_rotation_ne_zero K j),
    zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm,
    original_Coble_five_rotation_pow_mod K j (a.1.val+2*a.2.val)]
  rfl

theorem original_Coble_five_pair_term {h p : ℕ}
    (a : Grid h p) (w k : ℕ) (u₀ : ℤ) (b : Bool) (i : Fin 2) (j : Fin 5) :
    originalCobleRectangleShiftedPairTerm K (b,(i,j)) a w k u₀ =
      ((originalCobleFiveRotation K j)^(2*w))⁻¹ *
        (originalCobleFiveRotation K j)^(originalCobleRectangleUnshiftedCharacter a).val *
        originalCobleRectangleShiftedPairTerm K (b,(i,0)) a w k u₀ := by
  unfold originalCobleRectangleShiftedPairTerm
  rw [original_Coble_five_branch_rotation K b i j,
    original_Coble_five_representative_eq_branch_zero, ← mul_neg,
    original_Coble_P20_rotation_eval, original_Coble_five_c_rotation K b i j,
    mul_zpow, original_Coble_five_shifted_weight, mul_assoc, mul_div_assoc]

theorem original_Coble_five_rectangle_pair_covariance (h p t w : ℕ) (u₀ : ℤ)
    (a : Grid h p) (i : Fin 2) (j : Fin 5) (k : Fin (min h (t/2)+1)) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inr ((i,j),k)) a =
      ((originalCobleFiveRotation K j)^(2*w))⁻¹ *
        (originalCobleFiveRotation K j)^(originalCobleRectangleUnshiftedCharacter a).val *
        originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inr ((i,0),k)) a := by
  rw [original_Coble_rectangle_matrix_shifted_pair_entry,
    original_Coble_rectangle_matrix_shifted_pair_entry]
  simp only [original_Coble_five_pair_term K a w k.val u₀ false i j,
    original_Coble_five_pair_term K a w k.val u₀ true i j, ← mul_sub]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
