import EPIPaperISexticOriginalANormalizationSupport
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The scheme-theoretic marked fibres of the genuine original A-chart
normalization have the two original ordered branches and are reduced. This
module proves the ring statement, prior to transport to the actual Γ. -/
noncomputable section
open scoped Polynomial
namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- Simultaneous prescribed values at the actual twenty branch parameters. -/
theorem originalABranchValues_surjective (w : ActualE0BranchIndex → K) :
    ∃ b : SrcA K, ∀ j, originalOrderedABranchRead K j b = w j := by
  let a : ActualE0BranchIndex → K := originalOrderedABranchParameter K
  have hi : Function.Injective a := fun _ _ h =>
    twenty_squares K (congrArg (fun x : K => x ^ 2) h)
  obtain ⟨p, hp⟩ : ∃ p : K[X], ∀ j, p.eval (a j) = w j :=
    (Polynomial.exists_eval_eq_iff a w).2 (fun j k h => congrArg w (hi h))
  exact ⟨actualAChartXZPolynomial K p, fun j =>
    (originalOrderedABranchRead_polynomial K j p).trans (hp j)⟩

theorem originalA_exists_image_of_equal_pairs (b : SrcA K)
    (h : ∀ i : ActualE0PairIndex,
      originalOrderedABranchRead K (false, i) b = originalOrderedABranchRead K (true, i) b) :
    ∃ a : AffineImageRing K, actualImageFactorRing K a = b := by
  have hd : originalATenOrderedDifferencesR K b = 0 := by
    change originalATenOrderedDifferences K b = 0
    funext i
    exact (originalATenOrderedDifferences_apply K b i).trans (sub_eq_zero.mpr (h i))
  have hb : b ∈ (originalATenOrderedDifferencesR K).ker := LinearMap.mem_ker.mpr hd
  rw [originalATenOrderedDifferencesR_ker K] at hb
  change b ∈ LinearMap.range (Algebra.linearMap (AffineImageRing K) (SrcA K)) at hb
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hb
  exact ⟨a, ha⟩

/-- The actual two normalization values, with the roster's original order. -/
def originalAMarkedPairEval (i : ActualE0PairIndex) : SrcA K →ₐ[K] K × K :=
  (originalOrderedABranchRead K (false, i)).prod (originalOrderedABranchRead K (true, i))

theorem originalAMarkedPairEval_surjective (i : ActualE0PairIndex) :
    Function.Surjective (originalAMarkedPairEval K i) := by
  classical
  intro z
  let w : ActualE0BranchIndex → K := fun j =>
    if j.1 = false then z.1 else z.2
  obtain ⟨b, hb⟩ := originalABranchValues_surjective K w
  refine ⟨b, Prod.ext ?_ ?_⟩
  · change originalOrderedABranchRead K (false, i) b = z.1
    exact (hb (false, i)).trans (ite_eq_left rfl)
  · change originalOrderedABranchRead K (true, i) b = z.2
    have htrue : (true : Bool) ≠ false := by decide
    exact (hb (true, i)).trans (ite_eq_right htrue)

end EPIPaperISexticProj
