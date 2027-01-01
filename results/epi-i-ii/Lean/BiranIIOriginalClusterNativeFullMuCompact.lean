import BiranIIOriginalClusterNativeFullMuAsymptotic
import BiranIIOriginalClusterNativeMovingFromOriginal
import BiranIIOriginalClusterNativeSingletonFromOriginal
import BiranIIOriginalFullMuLocalChoice
import BiranIIOriginalCompactAlignedFamily
import EPI.AsymptoticRelabel

/-! Exact original Theorem 11.1 all local v choices with μ=min(v,κ), no lower κ threshold. Real native same marked X, compact original directions, one threshold for every nonnegative integral list and every degree. -/
namespace BiranII.OriginalClusterNativeFullMuCompact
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
theorem actual_original_cluster_native_full_mu_compact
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
    (F : Type*) [Field F] [CharZero F] :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (O : J → Cluster k) (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (O r.1) r.2)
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
      ∃ M : ℝ, 0 < M ∧ ∀ m : Labels I J → ℕ,
        EPI.Quartet.Asymptotic.unit m ∈ Q → M ≤ EPI.Quartet.Asymptotic.radius m →
        Simultaneous F m := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,_hInter⟩ :=
    actual_original_cluster_full_native_intersections p hp o s hs a e
      hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  have hTransSlice (y : Input I J) (hy : y ∈ Q) : transform y ∈ slice (Labels I J) :=
    BiranII.OriginalFullMuLocalChoice.actual_original_transformed_unit_slice y (hSlice y hy)
  have hLocal' : ∀ y ∈ Q,
      (kappa (transform y)+2*min 1 (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min 1 (kappa (transform y)) < excess (transform y) j) ∨
      ((∃ b : J × Fin 3, 0 < transform y (.inr (b.1,b.2.succ)) ∧
        (kappa (transform y)+2*transform y (.inr (b.1,b.2.succ)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+transform y (.inr (b.1,b.2.succ)) < excess (transform y) j)) ∨
       ∃ i : I, 0 < transform y (.inl i) ∧
        (kappa (transform y)+2*transform y (.inl i) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+transform y (.inl i) < excess (transform y) j)) :=
    fun y hy => BiranII.OriginalFullMuLocalChoice.actual_original_full_mu_local_choice
      y (hSlice y hy) (hLocal y hy)
  let D := {m : Labels I J → ℕ // EPI.Quartet.Asymptotic.unit m ∈ Q ∧
    0 < EPI.Quartet.Asymptotic.radius m}
  obtain ⟨sym,q,n,_hOrient,hAlign,hg,hRfun,hXfun,hRpos⟩ :=
    BiranII.OriginalCompactAlignedFamily.actual_original_compact_aligned_family o Q hPos
  let w (t : D) := t.val ∘ (sym t).val
  have hThreshold : ∃ M : ℝ, ∀ t : D,
      EPI.Quartet.Asymptotic.unit t.val ∈ Q →
      M ≤ EPI.Quartet.Asymptotic.radius t.val → Simultaneous F t.val := by
    apply compact_threshold hCompact
    intro y hy l hLim hr
    have hLim' : Tendsto (fun t : D =>
        transform (EPI.Quartet.Asymptotic.unit (totalWeight (n t) (q t)))) l (𝓝 (transform y)) := by
      rw [hXfun]
      exact continuous_transform.continuousAt.tendsto.comp hLim
    have hr' : Tendsto (fun t : D =>
        EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) l atTop := by
      rw [hRfun]
      exact hr
    have hResult : ∀ᶠ t in l, Simultaneous F (totalWeight (n t) (q t)) := by
      rcases hLocal' y hy with hMargin|hMov
      · obtain ⟨_hSame,_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,hResult⟩ :=
          actual_original_cluster_native_full_mu_asymptotic p hp o s hs a e
            hKeep hOther hCoe hRatio l q hAlign n hRpos hr' (transform y) (hTransSlice y hy)
            hLim' (hκ y hy) (hPos y hy) hMargin F
        exact hResult (hNative y hy)
      · rcases hMov with ⟨b,hPosB,hMargin⟩|⟨i,hPosI,hMargin⟩
        · obtain ⟨_hSame,_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,hResult⟩ :=
            actual_original_cluster_native_moving_from_original p hp o s hs a e
              hKeep hOther hCoe hRatio b l q hAlign n hRpos hr' (transform y) (hTransSlice y hy)
              hLim' (hκ y hy) hPosB (hPos y hy) hMargin F
          exact hResult (hNative y hy)
        · obtain ⟨_hSame,_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,hResult⟩ :=
            actual_original_cluster_native_singleton_from_original p hp o s hs a e
              hKeep hOther hCoe hRatio i l q hAlign n hRpos hr' (transform y) (hTransSlice y hy)
              hLim' (hκ y hy) hPosI (hPos y hy) hMargin F
          exact hResult (hNative y hy)
    refine hResult.mono ?_
    intro t ht
    apply reindex_exact (sym t).val t.val
    change Simultaneous F (w t)
    rwa [hg t] at ht
  obtain ⟨M,hM⟩ := hThreshold
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),fun v hv hV => ?_⟩
  let t : D := ⟨v,hv,zero_lt_one.trans_le ((le_max_left ..).trans hV)⟩
  exact hM t hv ((le_max_right ..).trans hV)

end
end BiranII.OriginalClusterNativeFullMuCompact
