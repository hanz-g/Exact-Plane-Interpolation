import BiranIIOriginalClusterNativeMovingUniform
import Mathlib.Topology.Order.Compact

/-! Literal compact-uniform form of Paper II, Lemma 11.3. On the same original marked geometry,
the previously proved uniform band estimate gives one threshold for every direction in a compact
Q of native real-nef unit directions with positive κ. Continuity of κ gives an attained positive
minimum and finite maximum; the empty compact set is vacuous. The d and s bounds are exactly the
quantitative bounds implied by (11.2), with no additional special/degree/v test. -/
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

theorem actual_original_cluster_native_moving_compact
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
    :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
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
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hBand⟩ :=
    actual_original_cluster_native_moving_uniform p hp o s hs a e hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX C Geo Q hQ hDirs C₀ Smax hC hS ε hε
  by_cases hne : Q.Nonempty
  · have hcont : Continuous (fun y : Input I J => kappa y) := by
      unfold kappa
      fun_prop
    obtain ⟨ymin,hymin,hmin⟩ := hQ.exists_isMinOn hne hcont.continuousOn
    obtain ⟨ymax,hymax,hmax⟩ := hQ.exists_isMaxOn hne hcont.continuousOn
    obtain ⟨T,hT,hUniform⟩ :=
      hBand C₀ Smax (kappa ymin) (kappa ymax) hC hS
        (hDirs ymin hymin).2.1 (hDirs ymax hymax).2.1.le ε hε
    refine ⟨T,hT,?_⟩
    intro R₀ hR y hy
    exact hUniform R₀ hR y (hDirs y hy).1
      (isMinOn_iff.mp hmin y hy) (isMaxOn_iff.mp hmax y hy) (hDirs y hy).2.2
  · refine ⟨1,by norm_num,?_⟩
    intro _R₀ _hR y hy
    exact (hne ⟨y,hy⟩).elim
end
end BiranII.OriginalClusterNativeMovingCompact
