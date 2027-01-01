import BiranIIOriginalClusterNativeSingletonAsymptotic
import BiranIIOriginalClusterMovedSingletonNativeCharts
import BiranIIOriginalClusterFullNativeNefTransfer

/-! Actual original §11.1 proper singleton choice. Move only the chosen ordinary proper mark once, to its strict very general actual p′ with genuine native charts and unchanged labelled near roster. Transfer the same original native nef neighborhood and apply the verified singleton asymptotic estimate with literal unchanged q,n (no replace-chart needed). Original principal all-degree conclusion on the same incoming list. -/
namespace BiranII.OriginalClusterNativeSingletonFromOriginal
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
variable {k : Type u} [Field k] [CharZero k] [Uncountable k]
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

open BiranII.OriginalClusterSignedDegreeRowReadback
open EPI.Endpoint
open BiranII.OriginalClusterAlignedNativeRoster
open BiranII.OriginalSignedTransitionCriticalInputs
open BiranII.OriginalClusterOrderAtSigned
open EPI.Quartet.Criteria
open EPIShared.ActualAtSitesMatrix
open BiranII.OriginalClusterUniformSingletonMarkedSpecialBounds
open BiranII.OriginalClusterNativeSingletonAsymptotic
open BiranII.OriginalClusterMovedSingletonNativeCharts BiranII.OriginalClusterFullNativeNefTransfer
open BiranII.OriginalMovingSingletonPlaneRank
theorem actual_original_cluster_native_singleton_from_original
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
    (chosen : I)
    {T : Type v} (l : Filter T)
    (q : T → J → Cluster k) (hAlign : ∀ t j, aligned (q t j) (o j))
    (n : T → I → ℕ)
    (hR : ∀ t, 0 < EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t)))
    (hr : Tendsto (fun t => EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) l atTop)
    (x : Input I J) (hx : x ∈ slice (Labels I J))
    (hLim : Tendsto (fun t => transform (unit (totalWeight (n t) (q t)))) l (𝓝 x))
    (hκ : 0 < kappa x) (hvx : 0 < x (.inl chosen)) (hPos : ∀ j, 0 < excess x j)
    (hMargin : kappa x+2*(x (.inl chosen)) < (∑ j, excess x j) ∨
      ∃ h : J, kappa x+(x (.inl chosen)) < excess x h)
    (F : Type*) [Field F] [CharZero F] :
    let _r (t : T) := EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))
    let _xT (t : T) := transform (unit (totalWeight (n t) (q t)))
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
    (∀ t, m (q t) = m o) ∧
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
      (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo y) →
      ∀ᶠ t in l, Simultaneous F (totalWeight (n t) (q t)) := by
  classical
  intro r xT I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  have hSame (t : T) : m (q t) = m o :=
    actual_original_aligned_clusters_same_native_full_roster p (q t) o s a e hKeep (hAlign t)
  obtain ⟨t,hp',s',hs',a',e',hKeep',hOther',hCoe',hRatio',
      _hT,_hMove,_hFixed,hConv,hEff⟩ :=
    actual_original_cluster_moved_singleton_native_charts p hp o chosen
  let p' := actualOriginalMovingSingletonProper p chosen t
  have hNef := actual_original_cluster_full_native_nef_transfer p hp o s hs a e hKeep hOther hCoe hRatio
    p' hp' s' hs' a' e' hKeep' hOther' hCoe' hRatio' hEff
  obtain ⟨hInt₀,hNoeth₀,hProj₀,hFact₀,
      hdim₀,_hInt₁,_hNoeth₁,_hProj₁,_hFact₁,_hdim₁,hCart₁,hCart₂₀,_hCart₁₁,_hCart₂₁,hTransfer⟩ :=
    hNef
  refine ⟨hSame,hInt₀,hNoeth₀,hProj₀,hFact₀,hdim₀,hCart₁,hCart₂₀,?_⟩
  intro intX noethX projX factX Geo hNative
  have hMoveConv (n : I → ℕ) (w : J → Orders) (d h : ℕ) :
      let F (b : ℕ) := EPI.Endpoint.dimensions p'
        (actualOriginalMovingSingletonOrder n chosen b) o w (d+1)
      2*F (h+1) ≤ F h+F (h+2)+1 :=
    (hConv n w d h).1
  obtain ⟨_hSame,_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,hResult⟩ :=
    actual_original_cluster_native_singleton_asymptotic p' hp' o s' hs' a' e'
      hKeep' hOther' hCoe' hRatio' chosen hMoveConv l q hAlign n hR hr x hx
      hLim hκ hvx hPos hMargin F
  exact hResult (hTransfer.2 x hNative)

end
end BiranII.OriginalClusterNativeSingletonFromOriginal
