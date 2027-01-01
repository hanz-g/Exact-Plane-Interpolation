import EPIPaperISexticOriginalCobleOppositeCompletedRulingRead
import EPIPaperISexticOriginalCobleOppositeCompletedCoefficientOrder
import EPICobleOppositeHomogeneousEigenMonomial

/-! At the actual completed original z-fibre, the exact homogeneous
transform maps an expansion in the two named eigenforms coefficient
by coefficient. The target coefficients satisfy exactly the local
weight thresholds (including possible poles before imposing them).
No claim about the original global W extends from this local result. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer MvPolynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev completedOppositeFormMinus (i : ActualE0BranchIndex) :=
  oppositeEigenMinus (cobleCompletionInto K (completedOppositeRoot K i))
abbrev completedOppositeFormPlus (i : ActualE0BranchIndex) :=
  oppositeEigenPlus (cobleCompletionInto K (completedOppositeRoot K i))

def originalCompletedEigenCoefficient (i : ActualE0BranchIndex) (h : ℕ) (u₀ : ℤ)
    (d : CobleCompletedZFrac K) (j : Fin (h+1)) : CobleCompletedZFrac K :=
  completedOppositeScale K i u₀ * (completedOppositeNegative K i)^(2*j.val) *
    (completedOppositePositive K i)^(2*(h-j.val)) * d

theorem original_completed_opposite_expansion_read
    (i : ActualE0BranchIndex) (h : ℕ) (u₀ : ℤ) (F : BinaryForm (RatFunc K) h)
    (d : Fin (h+1) → CobleCompletedZFrac K)
    (hF : MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val =
      ∑ j : Fin (h+1), C (d j) * (completedOppositeFormMinus K i)^j.val *
        (completedOppositeFormPlus K i)^(h-j.val)) :
    MvPolynomial.map (originalCobleOppositeCompletedRatMap K i)
      (originalCobleOppositeFractionTransform K h u₀ F).val =
      ∑ j : Fin (h+1), C (originalCompletedEigenCoefficient K i h u₀ (d j) j) *
        (completedOppositeFormMinus K i)^j.val * (completedOppositeFormPlus K i)^(h-j.val) := by
  classical
  rw [original_opposite_Homogeneous_after_actual_completion]
  let ψ := cobleCompletionInto K (completedOppositeRoot K i)
  let z := completedOppositeZ K i
  let a := completedOppositeEven K i
  let b := completedOppositeOdd K i
  let m := completedOppositeNegative K i
  let p := completedOppositePositive K i
  let s := completedOppositeScale K i u₀
  obtain ⟨hz,hm,hp⟩ := original_completed_ruling_eigenvalues K i
  change C s * rulingChange a b (z*b) a (MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val) = _
  rw [hF,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ =>
    ruling_scaled_homogeneous_eigenMonomial ψ z a b m p s (d j) j.val (h-j.val) hz hm hp)

theorem original_completed_opposite_expansion_order_iff
    (i : ActualE0BranchIndex) (h t : ℕ) (u₀ : ℤ) (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (d : Fin (h+1) → CobleCompletedZFrac K) :
    (∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      ((t : ℤ)-2*(j.val : ℤ)).toNat (originalCompletedEigenCoefficient K i h u₀ (d j) j)) ↔
    (∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      (u₀-2*((h : ℤ)-(j.val : ℤ))).toNat (d j)) := by
  apply forall_congr'
  intro j
  have hj : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
  apply original_coble_opposite_completed_coefficient_order K i h j.val t hj u₀ ht
  unfold originalCompletedEigenCoefficient
  rw [show completedOppositeScale K i u₀ =
    (oppositeLocalInto K (oppositeLocalDeterminantFactor K i))^(-u₀) from
    congrArg (fun z : CobleCompletedZFrac K => z^(-u₀)) (original_coble_completed_ratio_p2 K i)]

end EPIPaperISexticProj.E0AlgebraicSpecialization
