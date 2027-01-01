import EPIPaperISexticOriginalCobleWBinaryCompletedRepresentation
import EPICobleOppositeCompletedShiftTranslation
import EPICobleFractionalTriangularEigenOrderReverse

/-! The original inverse binary eigenweight on the same z-fibre
becomes the weighted completed polynomial at the opposite root −a.
The actual paired shift and reversal of the eigen array are proved,
rather than introducing an independently chosen root. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer
open EPI.CobleOppositeActualFormalSquareRoot EPI.CobleWeightedPolynomialCoefficientIdeal
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedCartierLift
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := CobleCompletedZFrac K
private abbrev e := cobleCompletionInto K
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i

theorem original_Coble_actual_inverse_eigen_orders_imply_opposite_completed_weight
    (G : WChartRing K) (h p u₀ : ℕ) (hG : G.natDegree ≤ p)
    (hCoe : ∀ k, (G.coeff k).natDegree ≤ h) (i : ActualE0BranchIndex)
    (hEigen : ∀ j : Fin (h+1), FractionalAtLeast (e K) PowerSeries.X
      ((u₀ : ℤ)-2*((h : ℤ)-(j.val : ℤ))).toNat
      (originalCompletedEigenArray K i h (originalCobleWPolynomialBinaryForm K G h p) j)) :
    completedShiftMap K (-a K i) G ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X u₀ := by
  let F := originalCobleWPolynomialBinaryForm K G h p
  let b := originalCompletedEigenArray K i h F
  let ψ := formalRoot (a K i)
  let c := 2*ψ
  let R := completedShiftMap K (a K i) G
  let S := completedShiftMap K (-a K i) G
  have ha : a K i ≠ 0 :=
    EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  have hψ : IsUnit ψ := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [formalRoot_constant]
    exact isUnit_iff_ne_zero.mpr ha
  have h₂ : IsUnit (2 : PowerSeries K) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_ofNat]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hc : IsUnit (-c) := (h₂.mul hψ).neg
  have hRep : R.map (e K) = triangularEigenExpansion h (e K c) b :=
    (original_W_binary_completed_representation K i G h p hG hCoe).trans
      ((congrArg (originalCompletedShiftedHomogeneousEval K i)
        (originalCompletedEigenArray_expand K i h F)).trans
          (original_completed_shifted_eigen_expansion_eval K i h b))
  have hShift : S = R.comp (Polynomial.X-Polynomial.C c) :=
    original_completed_shift_opposite_translation K (a K i) ha G
  have hRead : S.map (e K) =
      triangularEigenExpansion h (e K (-c)) (fun j => b (Fin.revPerm j)) := by
    rw [hShift,Polynomial.map_comp,hRep,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      triangularEigenExpansion_opposite_translation,map_neg]
  have hB (j : Fin (h+1)) : FractionalAtLeast (e K) PowerSeries.X (u₀-2*j.val)
      (b (Fin.revPerm j)) := by
    have hj : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
    have hv : (Fin.revPerm j).val = h-j.val := by
      rw [Fin.revPerm_apply,Fin.val_rev]
      omega
    have hn : ((u₀ : ℤ)-2*((h : ℤ)-((Fin.revPerm j).val : ℤ))).toNat =
        u₀-2*j.val := by rw [hv]; omega
    have h := hEigen (Fin.revPerm j)
    rw [hn] at h
    exact h
  exact fractional_eigen_orders_force_integral_weighted_polynomial (e K)
    (IsFractionRing.injective (PowerSeries K) (L K)) PowerSeries.X (-c) hc h u₀ S
    (fun j => b (Fin.revPerm j)) hRead hB

end EPIPaperISexticProj.E0AlgebraicSpecialization
