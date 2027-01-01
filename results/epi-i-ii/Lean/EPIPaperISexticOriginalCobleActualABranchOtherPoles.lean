import EPIPaperISexticOriginalCobleActualABranchRationalGerm

/-! On the original affine normalization A chart, deleting the pole of
one named branch leaves a genuine germ at that branch. The single sum
uses the same twenty values, hence works for the prescribed arc without
selecting different corrections for the two branches of a marked point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalOrderedABranchParameter K
private abbrev ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)

def originalCobleActualABranchPole (χ : ActualE0BranchIndex → K) (j : ActualE0BranchIndex) :
    RatFunc K :=
  ι K (Polynomial.C (χ j)) / ι K (Polynomial.X-Polynomial.C (a K j))

def originalCobleActualABranchRationalCorrection (χ : ActualE0BranchIndex → K) : RatFunc K :=
  ∑ j : ActualE0BranchIndex, originalCobleActualABranchPole K χ j

theorem originalCobleActualABranchRationalCorrection_others_regular
    (χ : ActualE0BranchIndex → K) (j : ActualE0BranchIndex) :
    ∃ s : Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal,
      originalCobleActualABranchGermRational K j s =
        originalCobleActualABranchRationalCorrection K χ - originalCobleActualABranchPole K χ j := by
  classical
  let q := originalCobleActualABranchPrime K j
  let A := Localization.AtPrime q.asIdeal
  let φ : A →+* RatFunc K := originalCobleActualABranchGermRational K j
  let S := (Finset.univ : Finset ActualE0BranchIndex).erase j
  let p := originalCobleActualABranchPole K χ
  have hLift (k : ActualE0BranchIndex) (hk : k ∈ S) : ∃ x : A, φ x = p k := by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hneq : a K j ≠ a K k :=
      fun e => hkj ((twenty_squares K (congrArg (fun x : K => x^2) e)).symm)
    have hD : (Polynomial.X-Polynomial.C (a K k)).eval (a K j) ≠ 0 := by
      simpa only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using sub_ne_zero.mpr hneq
    exact originalCobleActualABranch_rational_fraction_regular K j
      (Polynomial.C (χ k)) (Polynomial.X-Polynomial.C (a K k)) hD
  let x (k : ActualE0BranchIndex) : A := if hk : k∈S then (hLift k hk).choose else 0
  refine ⟨∑ k ∈ S, x k,?_⟩
  change φ (∑ k ∈ S, x k) = (∑ k : ActualE0BranchIndex, p k) - p j
  calc
    _ = ∑ k ∈ S, φ (x k) := map_sum φ _ _
    _ = ∑ k ∈ S, p k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show x k = (hLift k hk).choose from dite_eq_left hk]
      exact (hLift k hk).choose_spec
    _ = _ := (sub_eq_of_eq_add (Finset.sum_erase_add Finset.univ p (Finset.mem_univ j)).symm).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
