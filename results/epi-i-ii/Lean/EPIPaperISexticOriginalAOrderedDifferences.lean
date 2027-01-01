import EPIPaperISexticActualE0AlgebraicSpecialization
import EPIPaperISexticActualAChartPointParamReadback
import Mathlib.LinearAlgebra.Lagrange

/-! Paper I §13.6: differences of the original marks on the genuine A
chart, lifted by polynomial interpolation in its literal X/Z coordinate. -/
noncomputable section
open scoped Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalOrderedABranchParameter (j : ActualE0BranchIndex) : K :=
  EPI.Roster.embed K (EPI.Roster.model.branch j)

theorem originalOrderedABranchUnit (j : ActualE0BranchIndex) :
    IsUnit (originalOrderedABranchParameter K j) :=
  isUnit_iff_ne_zero.mpr
    (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) j)

def originalOrderedABranchRead (j : ActualE0BranchIndex) : SrcA K →ₐ[K] K :=
  actualAChartPointAt K (originalOrderedABranchParameter K j) (originalOrderedABranchUnit K j)

theorem originalOrderedABranchRead_polynomial (j : ActualE0BranchIndex) (p : K[X]) :
    originalOrderedABranchRead K j (actualAChartXZPolynomial K p) =
      p.eval (originalOrderedABranchParameter K j) := by
  let a := originalOrderedABranchParameter K j
  have h₁ : originalOrderedABranchRead K j (actualAChartXZPolynomial K p) =
      (Polynomial.aeval a : K[X] →ₐ[K] K) p :=
    DFunLike.congr_fun (actualAChartPointAt_polynomial K a (originalOrderedABranchUnit K j)) p
  exact h₁.trans (congrFun (Polynomial.coe_aeval_eq_eval a) p)

def originalATenOrderedDifferences : SrcA K →ₗ[K] (ActualE0PairIndex → K) :=
  LinearMap.pi (fun i =>
    (originalOrderedABranchRead K (false, i)).toLinearMap -
      (originalOrderedABranchRead K (true, i)).toLinearMap)

theorem originalATenOrderedDifferences_apply (b : SrcA K) (i : ActualE0PairIndex) :
    originalATenOrderedDifferences K b i =
      originalOrderedABranchRead K (false, i) b - originalOrderedABranchRead K (true, i) b :=
  rfl

/-- Every tuple has a lift already in the polynomial subalgebra in X/Z.
The false mark gets the prescribed value, and its true companion gets zero. -/
theorem originalATenOrderedDifferences_polynomial_surjective (w : ActualE0PairIndex → K) :
    ∃ p : K[X], originalATenOrderedDifferences K (actualAChartXZPolynomial K p) = w := by
  let a : ActualE0BranchIndex → K := originalOrderedABranchParameter K
  let v : ActualE0BranchIndex → K := fun j => if j.1 then 0 else w j.2
  have hi : Function.Injective a := by
    intro j k h
    exact E0AlgebraicSpecialization.twenty_squares K (congrArg (fun x : K => x^2) h)
  obtain ⟨p, hp⟩ : ∃ p : K[X], ∀ j, p.eval (a j) = v j :=
    (Polynomial.exists_eval_eq_iff a v).2 (fun j k h => congrArg v (hi h))
  refine ⟨p, funext ?_⟩
  intro i
  rw [originalATenOrderedDifferences_apply, originalOrderedABranchRead_polynomial,
    originalOrderedABranchRead_polynomial]
  have hl : p.eval (originalOrderedABranchParameter K (false, i)) = w i := hp (false, i)
  have hr : p.eval (originalOrderedABranchParameter K (true, i)) = 0 := hp (true, i)
  rw [hl, hr, sub_zero]

theorem originalATenOrderedDifferences_surjective :
    Function.Surjective (originalATenOrderedDifferences K) := by
  intro w
  obtain ⟨p, hp⟩ := originalATenOrderedDifferences_polynomial_surjective K w
  exact ⟨actualAChartXZPolynomial K p, hp⟩

end EPIPaperISexticProj
