import BiranIIOriginalTheoremTenOneNativeRigid

/-! Paper II, Corollary 10.3 first assertion, on the literal actual original geometry. All even,
positive b, no odd budget term; only the two native tests for each chosen even subset. The
actual intrinsic chart and test data are inherited from Theorem 10.1. The independent
unconditional upper bound of Corollary 10.3 needs neither the budget nor any nef hypothesis. -/
namespace BiranII.OriginalCorollaryTenThreeNativeRigidExact
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z v
variable {k : Type u} [Field k] [CharZero k] [Uncountable k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem
open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.NativeOfficialMarkedRetainedLineComparison
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageEulerGeometry
open Scheme.IdealSheafData


open BiranII.OriginalClusterRetainedPlaneSystem
open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.NativeRealWeilIntersection
open TauCeti TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
open scoped TensorProduct


open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates


open BiranII.OriginalClusterRetainedNefEquivalence
open BiranII.OriginalClusterIndividualGeometricNefTests
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open BiranII.OriginalSelectedDirectionMarkChartIndependent

open Classical

open BiranII.OriginalIntrinsicChartData

open BiranII.OriginalIntrinsicRetainedNefData
open BiranII.OriginalNativeIndividualTestsOutput
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
open EPIShared.ActualAtSitesMatrix

open BiranII.OriginalTheoremTenOneNativeRigid

theorem actual_original_corollary_ten_three_native_exact
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (n : I → ℕ)
    (hEven : ∀ j, (o j).v.core.even = true)
    (hPos : ∀ j, 0 < (o j).v.core.b)
    (hBudget : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep) : ℕ) : ℝ) ≤
        Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ)) :
    ∃ P : Labels I J → k × k,
      Function.Injective (fun i => (P i).1) ∧ Function.Injective P ∧ ActualFin3AllSystems P ∧
      let Out := (originalFiniteProjectiveCenter P).blowup
      let _ : Out.Over (Spec (CommRingCat.of k)) :=
        ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫
          Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
      ∃ (C : Data p) (G : TestData C o keep),
        (∀ S : Finset (Even o), G.geo n (orderAt o ∅ ∅ S) ∧
          G.geo (Criteria.above n) (Criteria.shiftMarks (orderAt o ∅ ∅ S) keep)) → Criteria.Simultaneous k (totalWeight n o) ∧
        ∀ D : ℕ, Module.finrank k Γ(originalFiniteProjectiveWeightedLine P
            (totalWeight n o) (D : ℤ),⊤) =
          (D+1)*(D+2)/2 -
            ∑ l : Labels I J, (totalWeight n o l)*((totalWeight n o l)+1)/2 := by
  classical
  have hEvenHeight (j : J) (_hj : (o j).v.core.even = true) : 2 ≤ (o j).v.core.h := by
    have hb := hPos j
    have hh := (o j).v.core.half
    omega
  have hOddHeight : Criteria.Heights o := by
    intro j hj
    rw [hEven j] at hj
    contradiction
  let _ : IsEmpty (Odd o) := ⟨fun j => by
    have hj := j.property.1
    rw [hEven j.val] at hj
    contradiction⟩
  have hBudget' : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep + 4*Fintype.card (Odd o)) : ℕ) : ℝ) ≤
      Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ) := by
    simpa only [Fintype.card_eq_zero,Nat.mul_zero,Nat.add_zero] using hBudget
  obtain ⟨P,hFirst,hP,hAll,hNative⟩ :=
    actual_original_theorem_ten_one_native p hp o keep hPolicy n hEvenHeight hOddHeight hBudget'
  refine ⟨P,hFirst,hP,hAll,?_⟩
  intro Out ovOut
  let _ : Out.Over (Spec (CommRingCat.of k)) := ovOut
  obtain ⟨C,G,hCriterion⟩ := hNative
  refine ⟨C,G,?_⟩
  intro hTests
  have hEmpty (A : Finset (Odd o)) : A = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j => isEmptyElim j
  have hBoth : G.tests n := by
    refine ⟨?_,?_⟩
    · intro A S
      rw [hEmpty A]
      exact hTests S
    · intro B S
      rw [hEmpty B]
      exact hTests S
  exact hCriterion hBoth

end
end BiranII.OriginalCorollaryTenThreeNativeRigidExact
