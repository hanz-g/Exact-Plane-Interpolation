import BiranIIOriginalClusterFullNativeIntersections
import BiranIIOriginalClusterFullNativeNefReverse

/-! Exact full native X-to-X′ nef comparison. Given the two actual marked chart rosters and one implication from every effective system on the latter to the very same original list on the former, actual full native prime tests transfer all real nef inequalities and genuine relative neighborhoods. This is the geometric second half of the original singleton move. -/
namespace BiranII.OriginalClusterFullNativeNefTransfer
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
open TopologicalSpace Scheme.IdealSheafData
open BiranII.OriginalClusterSignedSameLineEndpoints

open BiranII.OriginalClusterSignedDegreeRows
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open EPI.Quartet.Asymptotic Filter Topology
open BiranII.OriginalClusterFullNativeIntersections BiranII.OriginalClusterFullNativeNefReverse

theorem actual_original_cluster_full_native_nef_transfer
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
    (p' : I ⊕ J → k × k) (hp' : Function.Injective p')
    (s' : J → R k) (hs' : ∀ j, s' j ≠ 0)
    (a' : ∀ _j : J, Fin 2 → actualReesIndex (center p'))
    (e' : ∀ (j : J) (i : Fin 2), Cut (center p') (a' j i) (s' j) ≃+*
      NativeSelectedCutRing (p' (.inr j)) i (s' j))
    (hKeep' : ∀ j, MvPolynomial.eval (markCoordinate (p' (.inr j))) (s' j) ≠ 0)
    (hOther' : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s' j ∈ markedIdeal (p' b))
    (hCoe' : ∀ j i f, e' j i (coefficient (center p') (a' j i) (s' j) f) =
      nativeSelectedCutBaseCoeff (p' (.inr j)) i (s' j) f)
    (hRatio' : ∀ (j : J) (i : Fin 2), e' j i (includeChart (center p') (a' j i) (s' j)
        (reesChartRatio (center p') (a' j i) (a' j i.rev))) =
      localizedDirectionCoefficient (p' (.inr j)) i (nativeCoeff (p' (.inr j)) i (s' j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p' (.inr j)) i))
    (hEff : ∀ (n : I → ℕ) (w : J → Orders) (d : ℕ),
      Criteria.EffectiveAt n o w p' d → Criteria.EffectiveAt n o w p d) :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let I₁' := originalFiniteProjectiveCenter p'
    let Y' := I₁'.blowup
    let β₁' := I₁'.blowupToBase
    let π' := originalGlobalFirstGround p'
    let m' (r : J × Fin 3) := originalSelectedNearRayMark p' (.inr r.1) (s' r.1)
      (a' r.1) (e' r.1) (hKeep' r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂' : Y'.IdealSheafData := ⨅ r, (m' r).ker
    let X' := I₂'.blowup
    let β' := I₂'.blowupToBase
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let _ : X'.Over (Spec (CommRingCat.of k)) := ⟨β' ≫ π'⟩
    ∃ (hInt₀ : IsIntegral X) (hNoeth₀ : IsNoetherian X)
      (hProj₀ : X.IsProjectiveOver k)
      (hFact₀ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim₀ : topologicalKrullDim X ≤ 2)
      (hInt₁ : IsIntegral X') (hNoeth₁ : IsNoetherian X')
      (hProj₁ : X'.IsProjectiveOver k)
      (hFact₁ : ∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x))
      (hdim₁ : topologicalKrullDim X' ≤ 2)
      (hCart₁₀ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂₀ : ∀ r, ((m r).ker.comap β).IsEffectiveCartier)
      (hCart₁₁ : ∀ i, ((originalPointX₀ (p' i).1 (p' i).2).ker.comap β₁').IsEffectiveCartier)
      (hCart₂₁ : ∀ r, ((m' r).ker.comap β').IsEffectiveCartier),
      let _ : IsIntegral X := hInt₀
      let _ : IsNoetherian X := hNoeth₀
      let _ : X.IsProjectiveOver k := hProj₀
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact₀
      let _ : IsIntegral X' := hInt₁
      let _ : IsNoetherian X' := hNoeth₁
      let _ : X'.IsProjectiveOver k := hProj₁
      let _ : ∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x) := hFact₁
      let Geo₀ (y : Input I J) : Prop := NativeRetainedRealNef k hdim₀
        (originalFiniteTwoStageRealClass p m hCart₁₀ hCart₂₀ 1
          (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
      let Geo₁ (y : Input I J) : Prop := NativeRetainedRealNef k hdim₁
        (originalFiniteTwoStageRealClass p' m' hCart₁₁ hCart₂₁ 1
          (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
      (∀ y, y ∈ slice (Labels I J) → Geo₀ y → Geo₁ y) ∧
      ∀ x : Input I J, (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo₀ y) →
        ∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo₁ y := by
  classical
  intro I₁ Y β₁ π m I₂ X β I₁' Y' β₁' π' m' I₂' X' β' ov₀ ov₁
  let _ : X.Over (Spec (CommRingCat.of k)) := ov₀
  let _ : X'.Over (Spec (CommRingCat.of k)) := ov₁
  obtain ⟨hInt₀,hNoeth₀,hProj₀,hFact₀,hdim₀,hCart₁₀,hCart₂₀,hForward⟩ :=
    actual_original_cluster_full_native_intersections p hp o s hs a e hKeep hOther hCoe hRatio
  obtain ⟨hInt₁,hNoeth₁,hProj₁,hFact₁,hdim₁,hCart₁₁,hCart₂₁,hReverse⟩ :=
    actual_original_cluster_full_native_nef_of_intersections p' hp' o s' hs' a' e'
      hKeep' hOther' hCoe' hRatio'
  refine ⟨hInt₀,hNoeth₀,hProj₀,hFact₀,hdim₀,hInt₁,hNoeth₁,hProj₁,hFact₁,hdim₁,
    hCart₁₀,hCart₂₀,hCart₁₁,hCart₂₁,?_⟩
  intro int₀ noeth₀ proj₀ fact₀ int₁ noeth₁ proj₁ fact₁ Geo₀ Geo₁
  let _ : IsIntegral X := int₀
  let _ : IsNoetherian X := noeth₀
  let _ : X.IsProjectiveOver k := proj₀
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fact₀
  let _ : IsIntegral X' := int₁
  let _ : IsNoetherian X' := noeth₁
  let _ : X'.IsProjectiveOver k := proj₁
  let _ : ∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x) := fact₁
  have hTransfer (y : Input I J) (hy : y∈slice (Labels I J)) (hN : Geo₀ y) : Geo₁ y := by
    have hI := hForward y hy hN
    exact hReverse y hy ⟨hI.exceptional,fun n w d he => hI.effective n w d (hEff n w d he)⟩
  refine ⟨hTransfer,fun x hN => ?_⟩
  filter_upwards [hN,self_mem_nhdsWithin] with y hy hySlice
  exact hTransfer y hySlice hy


end
end BiranII.OriginalClusterFullNativeNefTransfer
