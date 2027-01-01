import BiranIIOriginalClusterOneMovingDirectionVeryGeneral
import BiranIIOriginalClusterFullNativeIntersections
import BiranIIOriginalClusterFullNativeNefReverse

/-! The actual original one-moving-direction family carries the SAME real nef neighborhood after moving its single actual labelled near point: use both verified directions of the full-index native prime criterion on the two literal full blowup schemes, and the actual all-list H⁰ specialization. No relabelled or abstract numerical nef model is substituted. -/
namespace BiranII.OriginalClusterMovedNativeNefNeighborhood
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
open TopologicalSpace Scheme.IdealSheafData
open BiranII.OriginalClusterSignedSameLineEndpoints

open BiranII.OriginalClusterSignedDegreeRows
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open EPI.Quartet.Asymptotic Filter Topology
open BiranII.OriginalClusterOneMovingDirectionVeryGeneral
open BiranII.OriginalClusterFullNativeIntersections BiranII.OriginalClusterFullNativeNefReverse

theorem actual_original_cluster_moved_native_nef_neighborhood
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
    (j₀ : J) (r₀ : Fin 3) :
    let _ : DecidableEq J := Classical.decEq J
    let label : J × Fin 3 := (j₀,r₀)
    let i := originalNearPivot (originalClusterRayRoster (o j₀) r₀)
    let m := originalGlobalSelectedDirectionMark p (.inr j₀) i (s j₀)
      (a j₀ i) (e j₀ i) (hKeep j₀)
    let near (c : J → Cluster k) (r : J × Fin 3) :=
      originalSelectedNearRayMark p (.inr r.1) (s r.1) (a r.1) (e r.1)
        (hKeep r.1) (originalClusterRayRoster (c r.1) r.2)
    ∃ (t : k) (c : J → Cluster k),
      (∀ j, j≠j₀ → c j=o j) ∧ (∀ j, (c j).v = (o j).v) ∧
      near c label = m t ∧ (∀ r, r≠label → near c r = near o r) ∧
      (∀ (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℕ) (d h : ℕ),
        let H (b : ℕ) (r : J × Fin 3) := if r=label then b else nH r
        let w (b : ℕ) (j : J) : Orders := ⟨nV j,H b (j,0),H b (j,1),H b (j,2)⟩
        let F (O : J → Cluster k) (b : ℕ) := EPI.Endpoint.dimensions p n O (w b) (d+1)
        2*F c (h+1) ≤ F c h + F c (h+2) + 1 ∧ F c h ≤ F o h) ∧
      (∀ (n : I → ℕ) (w : J → Orders) (d : ℕ),
        Criteria.EffectiveAt n c w p d → Criteria.EffectiveAt n o w p d) ∧
      let I₁ := originalFiniteProjectiveCenter p
      let Y := I₁.blowup
      let β₁ := I₁.blowupToBase
      let π := originalGlobalFirstGround p
      let I₂ (O : J → Cluster k) : Y.IdealSheafData := ⨅ r, (near O r).ker
      let X (O : J → Cluster k) := (I₂ O).blowup
      let β (O : J → Cluster k) := (I₂ O).blowupToBase
      let _ : (X o).Over (Spec (CommRingCat.of k)) := ⟨β o ≫ π⟩
      let _ : (X c).Over (Spec (CommRingCat.of k)) := ⟨β c ≫ π⟩
      ∃ (hInt₀ : IsIntegral (X o)) (hNoeth₀ : IsNoetherian (X o))
        (hProj₀ : (X o).IsProjectiveOver k)
        (hFact₀ : ∀ x : X o, UniqueFactorizationMonoid ((X o).presheaf.stalk x))
        (hdim₀ : topologicalKrullDim (X o) ≤ 2)
        (hInt₁ : IsIntegral (X c)) (hNoeth₁ : IsNoetherian (X c))
        (hProj₁ : (X c).IsProjectiveOver k)
        (hFact₁ : ∀ x : X c, UniqueFactorizationMonoid ((X c).presheaf.stalk x))
        (hdim₁ : topologicalKrullDim (X c) ≤ 2)
        (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
        (hCart₂₀ : ∀ r, ((near o r).ker.comap (β o)).IsEffectiveCartier)
        (hCart₂₁ : ∀ r, ((near c r).ker.comap (β c)).IsEffectiveCartier),
        let _ : IsIntegral (X o) := hInt₀
        let _ : IsNoetherian (X o) := hNoeth₀
        let _ : (X o).IsProjectiveOver k := hProj₀
        let _ : ∀ x : X o, UniqueFactorizationMonoid ((X o).presheaf.stalk x) := hFact₀
        let _ : IsIntegral (X c) := hInt₁
        let _ : IsNoetherian (X c) := hNoeth₁
        let _ : (X c).IsProjectiveOver k := hProj₁
        let _ : ∀ x : X c, UniqueFactorizationMonoid ((X c).presheaf.stalk x) := hFact₁
        let Geo₀ (y : Input I J) : Prop := NativeRetainedRealNef k hdim₀
          (originalFiniteTwoStageRealClass p (near o) hCart₁ hCart₂₀ 1
            (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
        let Geo₁ (y : Input I J) : Prop := NativeRetainedRealNef k hdim₁
          (originalFiniteTwoStageRealClass p (near c) hCart₁ hCart₂₁ 1
            (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
        (∀ y, y ∈ slice (Labels I J) → Geo₀ y → Geo₁ y) ∧
        ∀ x : Input I J, (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo₀ y) →
          ∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo₁ y := by
  classical
  intro dec label i m near
  let _ : DecidableEq J := dec
  obtain ⟨t,c,hC,hCV,hMoved,hFixed,hConv,hEff⟩ :=
    actual_original_cluster_one_moving_direction_very_general p hp o s hs a e hKeep hOther hCoe hRatio j₀ r₀
  refine ⟨t,c,hC,hCV,hMoved,hFixed,hConv,hEff,?_⟩
  intro I₁ Y β₁ π I₂ X β ov₀ ov₁
  let _ : (X o).Over (Spec (CommRingCat.of k)) := ov₀
  let _ : (X c).Over (Spec (CommRingCat.of k)) := ov₁
  obtain ⟨hInt₀,hNoeth₀,hProj₀,hFact₀,hdim₀,hCart₁,hCart₂₀,hForward⟩ :=
    actual_original_cluster_full_native_intersections p hp o s hs a e hKeep hOther hCoe hRatio
  obtain ⟨hInt₁,hNoeth₁,hProj₁,hFact₁,hdim₁,_hCart₁',hCart₂₁,hReverse⟩ :=
    actual_original_cluster_full_native_nef_of_intersections p hp c s hs a e hKeep hOther hCoe hRatio
  refine ⟨hInt₀,hNoeth₀,hProj₀,hFact₀,hdim₀,hInt₁,hNoeth₁,hProj₁,hFact₁,hdim₁,
    hCart₁,hCart₂₀,hCart₂₁,?_⟩
  intro int₀ noeth₀ proj₀ fact₀ int₁ noeth₁ proj₁ fact₁ Geo₀ Geo₁
  let _ : IsIntegral (X o) := int₀
  let _ : IsNoetherian (X o) := noeth₀
  let _ : (X o).IsProjectiveOver k := proj₀
  let _ : ∀ x : X o, UniqueFactorizationMonoid ((X o).presheaf.stalk x) := fact₀
  let _ : IsIntegral (X c) := int₁
  let _ : IsNoetherian (X c) := noeth₁
  let _ : (X c).IsProjectiveOver k := proj₁
  let _ : ∀ x : X c, UniqueFactorizationMonoid ((X c).presheaf.stalk x) := fact₁
  have hTransfer (y : Input I J) (hy : y∈slice (Labels I J)) (hN : Geo₀ y) : Geo₁ y := by
    have hI := hForward y hy hN
    exact hReverse y hy ⟨hI.exceptional,fun n w d he => hI.effective n w d (hEff n w d he)⟩
  refine ⟨hTransfer,fun x hN => ?_⟩
  filter_upwards [hN,self_mem_nhdsWithin] with y hy hySlice
  exact hTransfer y hySlice hy

end
end BiranII.OriginalClusterMovedNativeNefNeighborhood
