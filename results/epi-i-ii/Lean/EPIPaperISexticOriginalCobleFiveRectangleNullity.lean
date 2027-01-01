import EPIPaperISexticOriginalCobleFivePairCovariance
import EPIPaperISexticOriginalCobleCriticalStripRankCriterion
import EPICobleFiveCharacterMatrix

/-! Paper I. Reorder the actual Euler rectangle by its five orbits,
    retaining four opposite branches and two pairs. Both types of rows
    have one common column character. No numerical rank is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.ProductTwistCoefficientBox EPI.CobleFiveCharacterKernel
open EPI.CobleManuscriptArithmetic EPIShared.ActualAtSitesMatrix BiranII
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalFiveRows (h p t u : ℕ) :=
  ((Bool × Fin 2) × Σ r : Fin (p+1), Fin (u-2*r.val)) ⊕
    (Fin 2 × Fin (min h (t/2)+1))

def originalFiveRowsEquiv (h p t u : ℕ) :
    (Fin 5 × OriginalFiveRows h p t u) ≃ OriginalCobleRectangleRowIndex h p t u where
  toFun
    | (j,.inl ((b,i),r)) => .inl ((b,(i,j)),r)
    | (j,.inr (i,k)) => .inr ((i,j),k)
  invFun
    | .inl ((b,(i,j)),r) => (j,.inl ((b,i),r))
    | .inr ((i,j),k) => (j,.inr (i,k))
  left_inv := by rintro ⟨_,(_|_)⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def originalFiveBase (h p t w : ℕ) (u₀ : ℤ) :
    Matrix (OriginalFiveRows h p t u₀.toNat) (Grid h p) K :=
  fun r a => originalCobleRectangleConstraintMatrix K h p t w u₀
    (originalFiveRowsEquiv h p t u₀.toNat (0,r)) a

def originalFiveScale (h p t w : ℕ) (u₀ : ℤ) :
    Fin 5 × OriginalFiveRows h p t u₀.toNat → K
  | (j,.inl (_,r)) => ((originalCobleFiveRotation K j)^(r.2.val+2*r.1.val))⁻¹
  | (j,.inr _) => ((originalCobleFiveRotation K j)^(2*w))⁻¹

theorem original_five_scale_ne_zero (h p t w : ℕ) (u₀ : ℤ)
    (r : Fin 5 × OriginalFiveRows h p t u₀.toNat) : originalFiveScale K h p t w u₀ r ≠ 0 := by
  rcases r with ⟨j,_|_⟩ <;>
    exact inv_ne_zero (pow_ne_zero _ (original_Coble_five_rotation_ne_zero K j))

theorem original_five_matrix_identification (h p t w : ℕ) (u₀ : ℤ) :
    (originalCobleRectangleConstraintMatrix K h p t w u₀).submatrix
      (originalFiveRowsEquiv h p t u₀.toNat) (Equiv.refl (Grid h p)) =
    characterFullMatrix K originalCobleRectangleUnshiftedCharacter
      (originalFiveBase K h p t w u₀) (originalCobleFiveRotation K)
      (originalFiveScale K h p t w u₀) := by
  funext r a
  rcases r with ⟨j,⟨⟨b,i⟩,r⟩|⟨i,k⟩⟩
  · change originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inl ((b,(i,j)),r)) a =
      ((originalCobleFiveRotation K j)^(r.2.val+2*r.1.val))⁻¹ *
        (originalCobleFiveRotation K j)^(originalCobleRectangleUnshiftedCharacter a).val *
        originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inl ((b,(i,0)),r)) a
    rw [original_Coble_rectangle_matrix_entry_monomial,original_Coble_rectangle_matrix_entry_monomial]
    exact original_Coble_five_rectangle_weight_monomial_covariance K h p u₀.toNat a b i j r
  · exact original_Coble_five_rectangle_pair_covariance K h p t w u₀ a i j k

def originalFiveBlockNullity (h p t w : ℕ) (u₀ : ℤ) (j : Fin 5) : ℕ :=
  Fintype.card (ChrCol (@originalCobleRectangleUnshiftedCharacter h p) j) -
    (characterBlockMatrix K originalCobleRectangleUnshiftedCharacter
      (originalFiveBase K h p t w u₀) j).rank

theorem original_rectangle_nullity_eq_five (d m : ℕ) :
    originalRectangleNullity K d m =
      ∑ j : Fin 5, originalFiveBlockNullity K (h d m) (p d m) (t d m) (varpi d) (u d m) j := by
  unfold originalRectangleNullity originalFiveBlockNullity
  rw [← Matrix.rank_submatrix _
      (originalFiveRowsEquiv (h d m) (p d m) (t d m) (u d m).toNat) (Equiv.refl _),
    original_five_matrix_identification]
  exact character_full_nullity_eq_sum K _ _ _ (original_Coble_five_rotation_injective K)
    _ (original_five_scale_ne_zero K _ _ _ _ _)

theorem original_critical_strip_exact_of_five (d m : ℕ) (hs : originalCriticalStripSquare d m)
    (hc : (∑ j : Fin 5, originalFiveBlockNullity K (h d m) (p d m) (t d m) (varpi d) (u d m) j)
      ≤ (d+2).choose 2 - 10*(m+1).choose 2) :
    planeExact (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) := by
  apply original_critical_strip_exact_of_rectangle K d m hs
  rw [original_rectangle_nullity_eq_five]
  exact hc

end EPIPaperISexticProj.E0AlgebraicSpecialization
