import BiranIIOriginalCorollaryTenThreeNativeRigidExact

namespace BiranII.OriginalCorollaryTenThreeNativeRigidExact.Literal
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

open BiranII.OriginalCorollaryTenThreeNativeRigidExact

theorem literal_actual_original_corollary_ten_three_native_exact
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (n : I → ℕ)
    (hEven : ∀ j, (o j).v.core.even = true)
    (hPos : ∀ j, 0 < (((o j).v.l-((o j).v.p+(o j).v.q+(o j).v.r))/2))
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
        let X := surface C o keep
        let _ : X.Over (Spec (CommRingCat.of k)) := groundOver C o keep
        let _ : IsIntegral X := G.hInt
        let _ : IsNoetherian X := G.hNoeth
        let _ : X.IsProjectiveOver k := G.hProj
        let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := G.hFact
        let Geo (b : I → ℕ) (w : J → Orders) : Prop :=
          let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
            (Real.sqrt (Criteria.normSq (Criteria.vector b w) : ℝ) ⊗ₜ[ℤ]
              Additive.ofMul (LineBundleClass.pullback
                (beta C o keep ≫ (originalFiniteProjectiveCenter p).blowupToBase)
                (originalPlaneHyperplaneClass k))) +
            (∑ i : I ⊕ J, ((Sum.elim b (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ) ⊗ₜ[ℤ]
              Additive.ofMul (LineBundleClass.pullback (beta C o keep) (mk (G.hCart₁ i).toInvertibleSheaf))) +
            ∑ r : Ret keep, (originalClusterNearWeight w (r.1.val,r.2) : ℝ) ⊗ₜ[ℤ]
              Additive.ofMul (mk (G.hCart₂ r).toInvertibleSheaf)
          ∀ η : CodimensionOnePoint X, 0 ≤
            (classIntersectionForm k G.hdim).baseChange ℝ N
              ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
        (∀ S : Finset (Even o), Geo n (orderAt o ∅ ∅ S) ∧
          Geo (Criteria.above n) (Criteria.shiftMarks (orderAt o ∅ ∅ S) keep)) →
        (∃ f : MvPolynomial (Labels I J × Bool) k,
          (∃ q : Labels I J → k × k, MvPolynomial.eval (BiranII.components q) f ≠ 0) ∧
          ∀ q : Labels I J → k × k, MvPolynomial.eval (BiranII.components q) f ≠ 0 →
            Function.Injective q ∧ ∀ D, BiranII.planeExact (totalWeight n o) q D) ∧
        ∀ D : ℕ, Module.finrank k Γ(originalFiniteProjectiveWeightedLine P
            (totalWeight n o) (D : ℤ),⊤) =
          (D+1)*(D+2)/2 -
            ∑ l : Labels I J, (totalWeight n o l)*((totalWeight n o l)+1)/2 := by
  have hb (j : J) : 0 < (o j).v.core.b := by
    have hl : (o j).v.l - ((o j).v.p+(o j).v.q+(o j).v.r) = (o j).v.core.h := by
      unfold EPI.Quartet.Diagram.l
      omega
    have h := hPos j
    rw [hl,EPI.Quartet.Core.half] at h
    exact h
  exact actual_original_corollary_ten_three_native_exact p hp o keep hPolicy n hEven hb hBudget

end
end BiranII.OriginalCorollaryTenThreeNativeRigidExact.Literal
