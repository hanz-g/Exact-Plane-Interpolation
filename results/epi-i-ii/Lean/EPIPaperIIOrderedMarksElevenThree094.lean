import BiranIIOriginalClusterNativeMovingCompact
import EPIPaperIIOriginalOrderedRays094

/-! Paper II, §11 on fixed geometric marks. The chart choice precedes all numerical data. -/
namespace BiranII.OriginalClusterNativeMovingCompact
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
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem

open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageSignedEuler

open BiranII.OriginalClusterSignedTwoStageCohomology
open BiranII.OriginalClusterSignedUpperEndpoint
open BiranII.OriginalFiniteTwoStageWeightedSignedClass
open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.NativeRealLineSectionIntersection
open BiranII.NativeIsoGroundGlobalSections
open TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
open BiranII.OriginalClusterSignedSameLineEndpoints

open BiranII.OriginalClusterSignedDegreeRows
open EPI.Incidence.Coble.GeometricNef

open BiranII.NativePositiveLineMovingDivisor
open BiranII.NativeChosenMovingPrimeIntersections
open BiranII.OriginalClusterNativeMovingCoordinates
open BiranII.OriginalClusterNativeMovingDegreeHZero
open BiranII.OriginalFiniteTwoStageNativeEulerLinearForm
open BiranII.OriginalFiniteTwoStageNativeMovingRealBounds
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open EPI.NativeMovingDivisor
open SchemeWeilDivisor TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open BiranII.OriginalClusterNativeMovingData
open BiranII.OriginalMovingCoordinateConcentration
open BiranII.OriginalMovingUniformEstimate
open BiranII.OriginalFullRetainedRealWeightReadback
open EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster

open BiranII.OriginalClusterNativeMovingUniformConsumer
open BiranII.OriginalMovingScalarTower
open BiranII.OriginalNativeFixedFreeLineBound

open BiranII.OriginalClusterNativeMovingUniform Filter Topology

theorem lemma_11_3_on_rays
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (D : J → Fin 3 → k × k) (hD : BiranII.OrderedRays.Distinct D)
    :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m := BiranII.OrderedRays.marks p hp D
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((m r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let C := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂
      let Geo (y : Input I J) : Prop :=
        ∀ η : CodimensionOnePoint X,
          0 ≤ ((classIntersectionForm k hdim).baseChange ℝ)
            (originalFiniteTwoStageRealClass p m hCart₁ hCart₂ 1
              (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
      ∀ (Q : Set (Input I J)), IsCompact Q →
        (∀ y ∈ Q, y ∈ slice (Labels I J) ∧ 0 < kappa y ∧ Geo y) →
      ∀ (C₀ Smax : ℝ), 0 ≤ C₀ → 0 ≤ Smax →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ (R₀ : ℝ), T ≤ R₀ →
        ∀ y ∈ Q,
        ∀ (d : ℕ) (u : I ⊕ J → ℤ) (v : J × Fin 3 → ℤ) (L : InvertibleSheaf X),
        LineBundleClass.mk L = C (d : ℤ) u v → (d : ℝ) ≤ R₀+C₀ →
        let S := (d : ℝ) - (∑ i, actualFullProperWeight y i*(u i : ℝ)) -
          ∑ b : J × Fin 3, y (.inr (b.1,b.2.succ))*(v b : ℝ)
        0 ≤ S → S ≤ Smax →
        (Module.finrank k Γ(L.obj,⊤) : ℝ)/R₀ ≤ max S (kappa y/2)+ε := by
  classical
  obtain ⟨o,ho⟩ := BiranII.OrderedRays.realize_marks p hp D hD
  let C := BiranII.OrderedRays.charts p hp
  rw [← ho C]
  exact actual_original_cluster_native_moving_compact p hp o
    C.s C.hs C.a C.e C.hKeep C.hOther C.hCoe C.hRatio

end
end BiranII.OriginalClusterNativeMovingCompact
