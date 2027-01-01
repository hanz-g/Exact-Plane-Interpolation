import BiranIIOriginalClusterNativeFullMuCompact
import BiranIIOriginalFiniteFin3OrdinaryVeryGeneralHZero
import BiranIIOriginalIntrinsicChartData

/-! The literal original Theorem 11.1. One compact threshold and one countable family of proper closed exceptional loci, with a rational tuple meeting every test. Native H0 on the same original ordinary Fin3 blowup in every degree, not merely a polynomial rank condition. -/
namespace BiranII.OriginalClusterNativeTheoremElevenOne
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
universe u w z v
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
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
open BiranII.OriginalClusterSignedDegreeEndpointFamily
open BiranII.OriginalClusterFullNativeIntersections
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalSignedTransitionAdjointNorm
open EPI.Quartet.Asymptotic
open Filter Topology


open BiranII.OriginalClusterSignedTransitionEndpoints
open BiranII.OriginalSignedTransitionEulerBound
open BiranII.OriginalSignedTransitionAffineMajorant

open BiranII.OriginalClusterNativeDegreeTransitionBound
open BiranII.OriginalClusterSignedDegreeRowReadback
open EPI.Endpoint
open BiranII.OriginalClusterNativeSpecialDegreeBounds
open BiranII.OriginalClusterAlignedNativeRoster
open BiranII.OriginalSignedTransitionCriticalInputs
open BiranII.OriginalClusterOrderAtSigned
open EPI.Quartet.Criteria
open BiranII.OriginalClusterUniformMarkedSpecialBounds
open EPIShared.ActualAtSitesMatrix
open BiranII.OriginalClusterNativeFullMuAsymptotic
open BiranII.OriginalClusterNativeMovingFromOriginal BiranII.OriginalClusterNativeSingletonFromOriginal
open BiranII.OriginalClusterNativeFullMuCompact
open BiranII.OriginalIntrinsicChartData
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
open EPI.CobleVeryGeneralSystems
theorem actual_original_cluster_native_theorem_eleven_one
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k)
    (Q : Set (Input I J)) (hCompact : IsCompact Q)
    (hSlice : ∀ y ∈ Q, y ∈ slice (Labels I J))
    (hκ : ∀ y ∈ Q, 0 < kappa (transform y))
    (hPos : ∀ y ∈ Q, ∀ j, 0 < excess (transform y) j)
    (hLocal : ∀ y ∈ Q,
      (kappa (transform y)+2*min 1 (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min 1 (kappa (transform y)) < excess (transform y) j) ∨
      ((∃ b : J × Fin 3, 0 < transform y (.inr (b.1,b.2.succ)) ∧
        (kappa (transform y)+2*min (transform y (.inr (b.1,b.2.succ))) (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min (transform y (.inr (b.1,b.2.succ))) (kappa (transform y)) < excess (transform y) j)) ∨
       ∃ i : I, 0 < transform y (.inl i) ∧
        (kappa (transform y)+2*min (transform y (.inl i)) (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min (transform y (.inl i)) (kappa (transform y)) < excess (transform y) j)))
    :
    ∃ C : BiranII.OriginalIntrinsicChartData.Data p,
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (O : J → Cluster k) (r : J × Fin 3) := C.mark r.1 (originalClusterRayRoster (O r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m o r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
     ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((m o r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let Geo (y : Input I J) : Prop :=
        NativeRetainedRealNef k hdim
          (originalFiniteTwoStageRealClass p (m o) hCart₁ hCart₂ 1
            (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
      (∀ y ∈ Q, ∀ᶠ z in 𝓝[slice (Labels I J)] (transform y), Geo z) →
      ∃ M : ℝ, 0 < M ∧
        ∃ f : SystemIndex (Labels I J) → GenericMarkRing k (ι := Labels I J),
          (∀ j, f j ≠ 0) ∧
          Dense {z : PrimeSpectrum (GenericMarkRing k (ι := Labels I J)) |
            ∀ j, z ∈ PrimeSpectrum.basicOpen (f j)} ∧
          (∃ P : Labels I J → k × k, ∀ j,
            MvPolynomial.eval₂Hom (RingHom.id k) (BiranII.components P) (f j) ≠ 0) ∧
          ∀ (P : Labels I J → k × k),
            (∀ j, MvPolynomial.eval₂Hom (RingHom.id k) (BiranII.components P) (f j) ≠ 0) →
            Function.Injective (fun i => (P i).1) ∧ Function.Injective P ∧
              ActualFin3AllSystems P ∧
              ∀ m : Labels I J → ℕ,
                EPI.Quartet.Asymptotic.unit m ∈ Q → M ≤ EPI.Quartet.Asymptotic.radius m →
                ∀ d : ℕ,
                  let X₀ := (originalFiniteProjectiveCenter P).blowup
                  let _ : X₀.Over (Spec (CommRingCat.of k)) :=
                    ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫ Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
                  let L := originalFiniteProjectiveWeightedLine P m (d : ℤ)
                  Module.finrank k Γ(L,⊤) = BiranII.tri (d+1)-BiranII.jetLength m := by
  classical
  obtain ⟨C⟩ := actual_original_intrinsic_chart_data_nonempty p hp
  refine ⟨C,?_⟩
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hBound⟩ :=
    actual_original_cluster_native_full_mu_compact p hp o C.s C.hs C.a C.e
      C.hKeep C.hOther C.hCoe C.hRatio Q hCompact hSlice hκ hPos hLocal k
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  obtain ⟨M,hM,hAll⟩ := hBound hNative
  obtain ⟨f,hf,hDense,hVG⟩ := actual_original_Fin3_very_general_all_systems k (Labels I J)
  obtain ⟨P₀,hP₀,_⟩ := EPI.CobleVeryGeneralSystems.avoid_additional_tests f hf (fun _ : Unit => 1) (fun _ => one_ne_zero)
  refine ⟨M,hM,f,hf,hDense,⟨P₀,hP₀⟩,?_⟩
  intro P hP
  obtain ⟨hP₁,hDistinct,hSys⟩ := hVG k (RingHom.id k) P hP
  refine ⟨hP₁,hDistinct,hSys,?_⟩
  intro w hw hR d X₀ ovX₀ L
  let _ : X₀.Over (Spec (CommRingCat.of k)) := ovX₀
  have hSim : Simultaneous k w := hAll w hw hR
  have hExact : genericExact k w (d+1) := by
    obtain ⟨g,hg,hsim⟩ := hSim
    exact ⟨g,hg,fun p hp => ⟨(hsim p hp).1,(hsim p hp).2 (d+1)⟩⟩
  unfold ActualFin3AllSystems at hSys
  exact (hSys w d).2.2.2 hExact

end
end BiranII.OriginalClusterNativeTheoremElevenOne
