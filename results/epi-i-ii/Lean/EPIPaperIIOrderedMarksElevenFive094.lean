import BiranIIOriginalNativeSortedCapExact
import EPIPaperIIOriginalOrderedRays094

/-! Paper II, §11 on fixed geometric marks. The chart choice precedes all numerical data. -/
namespace BiranII.OriginalNativeSortedCapExact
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
variable {k : Type u} [Field k] [CharZero k]
variable {N : ℕ}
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

open BiranII.OriginalClusterSignedDegreeEndpointFamily
open BiranII.OriginalClusterSignedDegreeRows
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open EPI.Quartet.Asymptotic

open Filter Topology
open BiranII.OriginalClusterFullNativeIntersections
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero

theorem corollary_11_5_on_rays
    (y : Fin N → ℝ) (hN : 35 ≤ N)
    (hSq : ∑ i, y i^2 = 1) (hSum : Real.sqrt ((N : ℝ)-1) < ∑ i, y i)
    (p : (Fin (N%4)) ⊕ (Fin (N/4)) → k × k) (hp : Function.Injective p)
    (D : Fin (N/4) → Fin 3 → k × k) (hD : BiranII.OrderedRays.Distinct D)
    (F : Type w) [Field F] [CharZero F] [Uncountable F] :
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
      let Geo (z : EPI.Quartet.Asymptotic.Input (Fin (N%4)) (Fin (N/4))) : Prop :=
        NativeRetainedRealNef k hdim
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂ 1
            (actualFullProperWeight z) (fun b : Fin (N/4) × Fin 3 => z (.inr (b.1,b.2.succ))))
      (∀ᶠ z in 𝓝[slice (Labels (Fin (N%4)) (Fin (N/4)))] (transform (y ∘ Cap.arrange y)),
        Geo z) →
      ∃ U : Set (Fin N → ℝ), y ∈ U ∧ asymptoticCone F U ∧
        ∃ P : Fin N → F × F, Function.Injective P ∧ ActualFin3AllSystems P ∧
          let Out := (originalFiniteProjectiveCenter P).blowup
          let _ : Out.Over (Spec (CommRingCat.of F)) :=
            ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫ Proj.toSpecCoeff (grade F)⟩
          ∀ Q : Set (Fin N → ℝ), IsCompact Q → Q ⊆ U →
            ∃ M : ℝ, 0 < M ∧ ∀ v : Fin N → ℕ,
              unitOrder (realOrders v) ∈ Q → M ≤ BiranII.radius (realOrders v) →
              ∀ d : ℕ, Module.finrank F Γ(originalFiniteProjectiveWeightedLine P v (d : ℤ),⊤) =
                BiranII.tri (d+1) - BiranII.jetLength v := by
  classical
  obtain ⟨o,ho⟩ := BiranII.OrderedRays.realize_marks p hp D hD
  let C := BiranII.OrderedRays.charts p hp
  rw [← ho C]
  exact actual_original_native_sorted_cap_exact y hN hSq hSum p hp o
    C.s C.hs C.a C.e C.hKeep C.hOther C.hCoe C.hRatio F

end
end BiranII.OriginalNativeSortedCapExact
