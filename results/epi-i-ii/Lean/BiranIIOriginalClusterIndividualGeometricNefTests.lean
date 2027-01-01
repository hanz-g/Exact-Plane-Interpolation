import BiranIIOriginalClusterRetainedNefEquivalence
import EPI.CriteriaNef

/-! Original Paper II Theorem 10.1 on one actual retained marked surface.
Each of the finite list tests is the native real nef condition on the
literal two-stage Picard class (unshifted and shifted only at retained
marks). The actual class equivalence transports those conditions into
the existing exact individual-tests theorem; no gluing or rank
calculation is repeated. -/
namespace BiranII.OriginalClusterIndividualGeometricNefTests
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
variable {k : Type u} [Field k] [CharZero k]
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
theorem actual_original_cluster_individual_geometric_nef_tests
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k) (hs : ∀ j, s j ≠ 0)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hOther : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b))
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i))
    (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (n : I → ℕ) (hHeights : Criteria.Heights o)
    (hBudget : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
          Criteria.count I keep + 4*Fintype.card (EPI.Quartet.Cluster.Odd o)) : ℕ) : ℝ) ≤ Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ)) :
    let RetJ := {j : J // keep j = true}
    let Ret := RetJ × Fin 3
    let ιR (r : Ret) : J × Fin 3 := (r.1.val,r.2)
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let mR (r : Ret) := m (ιR r)
    let I₂ : Y.IdealSheafData := ⨅ r, (mR r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((mR r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let Geo (b : I → ℕ) (w : J → Orders) : Prop :=
        NativeRetainedRealNef k hdim
          (originalFiniteTwoStageRealClass p mR hCart₁ hCart₂
            (Real.sqrt (Criteria.normSq (Criteria.vector b w) : ℝ))
            (fun j : I ⊕ J => ((Sum.elim b (fun i => (w i).l) : I ⊕ J → ℕ) j : ℝ))
            (fun r : Ret => (originalClusterNearWeight w (ιR r) : ℝ)))
      Criteria.Lists o (fun w => Geo n w ∧ Geo (Criteria.above n) (Criteria.shiftMarks w keep)) →
      ∀ (L : Type v) [Field L] [CharZero L], Criteria.Simultaneous L (totalWeight n o) := by
  classical
  intro RetJ Ret ιR I₁ Y β₁ π m mR I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hIff⟩ :=
    actual_original_cluster_retained_nef_equivalence p hp o s hs a e hKeep hOther hCoe hRatio keep
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hTests L fL chL
  let B : ℕ := 2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
    Criteria.count I keep + 4*Fintype.card (EPI.Quartet.Cluster.Odd o)
  let N := Criteria.normSq (totalWeight n o)
  have hSq := retained_product_bound B N 1 (by
    simpa only [Nat.cast_one,mul_one] using hBudget)
  have hNumerical : Criteria.Numerical n o (Criteria.count I keep) := by
    simpa only [Criteria.Numerical,B,N,one_pow,mul_one] using hSq
  have hSupported := Criteria.support_lists o keep hPolicy
  have hPair (w : J → Orders) (hS : Criteria.Supported w keep)
      (hG : Geo n w ∧ Geo (Criteria.above n) (Criteria.shiftMarks w keep)) :
      Criteria.NefPair p n o keep w := by
    have hShift : Criteria.Supported (Criteria.shiftMarks w keep) keep := by
      intro j hj
      simpa [Criteria.shiftMarks,Criteria.combine,Criteria.near,hj] using hS j hj
    exact ⟨(hIff n w hS).mp hG.1,
      (hIff (Criteria.above n) (Criteria.shiftMarks w keep) hShift).mp hG.2⟩
  have hPairs : Criteria.Lists o (Criteria.NefPair p n o keep) :=
    ⟨fun X S => hPair _ (hSupported.1 X S) (hTests.1 X S),
      fun Y T => hPair _ (hSupported.2 Y T) (hTests.2 Y T)⟩
  exact Criteria.individual_tests p n o keep hp hHeights hNumerical hPairs L

end
end BiranII.OriginalClusterIndividualGeometricNefTests
