import BiranIIOriginalIntrinsicChartData
import BiranIIOriginalClusterIndividualGeometricNefTests

/-! The surface is the second blowup at the retained original rays. The individual criterion tests the real total class with the shifted original list. The geometric instances and Cartier proofs are supplied here. -/
namespace BiranII.OriginalIntrinsicRetainedNefData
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
open BiranII.OriginalClusterIndividualGeometricNefTests
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open BiranII.OriginalSelectedDirectionMarkChartIndependent

open Classical

open BiranII.OriginalIntrinsicChartData

abbrev Ret (keep : J → Bool) := {j : J // keep j = true} × Fin 3

def retainedMark {p : I ⊕ J → k × k} (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) (r : Ret keep) :
    Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  C.mark r.1.val (originalClusterRayRoster (o r.1.val) r.2)

def retainedCenter {p : I ⊕ J → k × k} (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) : (originalFiniteProjectiveCenter p).blowup.IdealSheafData :=
  ⨅ r : Ret keep, (retainedMark C o keep r).ker

def surface {p : I ⊕ J → k × k} (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) : Scheme.{u} :=
  (retainedCenter C o keep).blowup

def beta {p : I ⊕ J → k × k} (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) : surface C o keep ⟶ (originalFiniteProjectiveCenter p).blowup :=
  (retainedCenter C o keep).blowupToBase

@[instance_reducible]
def groundOver {p : I ⊕ J → k × k} (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) : (surface C o keep).Over (Spec (CommRingCat.of k)) :=
  ⟨beta C o keep ≫ originalGlobalFirstGround p⟩

structure TestData {p : I ⊕ J → k × k} (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) where
  hInt : IsIntegral (surface C o keep)
  hNoeth : IsNoetherian (surface C o keep)
  hProj : let _ : (surface C o keep).Over (Spec (CommRingCat.of k)) := groundOver C o keep
    (surface C o keep).IsProjectiveOver k
  hFact : ∀ x : surface C o keep, UniqueFactorizationMonoid ((surface C o keep).presheaf.stalk x)
  hdim : topologicalKrullDim (surface C o keep) ≤ 2
  hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap
    (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier
  hCart₂ : ∀ r : Ret keep, ((retainedMark C o keep r).ker.comap (beta C o keep)).IsEffectiveCartier

def TestData.geo {p : I ⊕ J → k × k} {C : Data p} {o : J → Cluster k}
    {keep : J → Bool} (D : TestData C o keep) (b : I → ℕ) (w : J → Orders) : Prop :=
  let X := surface C o keep
  let _ : X.Over (Spec (CommRingCat.of k)) := groundOver C o keep
  let _ : IsIntegral X := D.hInt
  let _ : IsNoetherian X := D.hNoeth
  let _ : X.IsProjectiveOver k := D.hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := D.hFact
  NativeRetainedRealNef k D.hdim
    (originalFiniteTwoStageRealClass p (retainedMark C o keep) D.hCart₁ D.hCart₂
      (Real.sqrt (Criteria.normSq (Criteria.vector b w) : ℝ))
      (fun i : I ⊕ J => ((Sum.elim b (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ))
      (fun r : Ret keep => (originalClusterNearWeight w (r.1.val,r.2) : ℝ)))

def TestData.tests {p : I ⊕ J → k × k} {C : Data p} {o : J → Cluster k}
    {keep : J → Bool} (D : TestData C o keep) (n : I → ℕ) : Prop :=
  Criteria.Lists o (fun w => D.geo n w ∧ D.geo (Criteria.above n) (Criteria.shiftMarks w keep))

theorem actual_original_intrinsic_retained_nef_data
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (C : Data p) (o : J → Cluster k)
    (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (n : I → ℕ) (hHeights : Criteria.Heights o)
    (hBudget : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep + 4*Fintype.card (Odd o)) : ℕ) : ℝ) ≤
        Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ)) :
    ∃ D : TestData C o keep,
      D.tests n → Criteria.Simultaneous k (totalWeight n o) := by
  classical
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hTests⟩ :=
    actual_original_cluster_individual_geometric_nef_tests p hp o C.s C.hs C.a C.e
      C.hKeep C.hOther C.hCoe C.hRatio keep hPolicy n hHeights hBudget
  let D : TestData C o keep := ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂⟩
  refine ⟨D,?_⟩
  intro h
  exact hTests h k

end
end BiranII.OriginalIntrinsicRetainedNefData
