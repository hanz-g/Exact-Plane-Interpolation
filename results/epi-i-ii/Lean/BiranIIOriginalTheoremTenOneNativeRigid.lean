import BiranIIOriginalIntrinsicRetainedNefData
import BiranIIOriginalNativeIndividualTestsOutput

/-! Paper II, Theorem 10.1 with all original inputs and actual native output. The intrinsic
chart data and native retained test data are genuine inhabited rigid dependent records, with
independently verified literal readbacks. The original tests are evaluated on that actual marked
surface. The same universal-rank P is selected before testing, works in every degree, and no
rank proof is repeated. -/
namespace BiranII.OriginalTheoremTenOneNativeRigid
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

theorem actual_original_theorem_ten_one_native
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (n : I → ℕ)
    (_hEvenHeight : ∀ j, (o j).v.core.even = true → 2 ≤ (o j).v.core.h)
    (hHeights : Criteria.Heights o)
    (hBudget : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep + 4*Fintype.card (Odd o)) : ℕ) : ℝ) ≤
        Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ)) :
    ∃ P : Labels I J → k × k,
      Function.Injective (fun i => (P i).1) ∧ Function.Injective P ∧ ActualFin3AllSystems P ∧
      let Out := (originalFiniteProjectiveCenter P).blowup
      let _ : Out.Over (Spec (CommRingCat.of k)) :=
        ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫
          Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
      ∃ (C : Data p) (G : TestData C o keep),
        G.tests n → Criteria.Simultaneous k (totalWeight n o) ∧
        ∀ D : ℕ, Module.finrank k Γ(originalFiniteProjectiveWeightedLine P
            (totalWeight n o) (D : ℤ),⊤) =
          (D+1)*(D+2)/2 -
            ∑ l : Labels I J, (totalWeight n o l)*((totalWeight n o l)+1)/2 := by
  classical
  obtain ⟨P,hFirst,hP,hAll,hNative⟩ :=
    actual_native_simultaneous_criteria_one_VG k (Labels I J)
  refine ⟨P,hFirst,hP,hAll,?_⟩
  intro Out ovOut
  let _ : Out.Over (Spec (CommRingCat.of k)) := ovOut
  obtain ⟨C⟩ := actual_original_intrinsic_chart_data_nonempty p hp
  obtain ⟨G,hCriterion⟩ :=
    actual_original_intrinsic_retained_nef_data p hp C o keep hPolicy n hHeights hBudget
  refine ⟨C,G,?_⟩
  intro hTests
  have hS := hCriterion hTests
  refine ⟨hS,?_⟩
  intro D
  simpa only [BiranII.jetLength,BiranII.tri_formula] using hNative (totalWeight n o) hS D

end
end BiranII.OriginalTheoremTenOneNativeRigid
