import BiranIIOriginalClusterRetainedRealNefEquivalence
import BiranIIOriginalFullRetainedRealWeightReadback
import EPI.AsymptoticCone

/-! Original Paper II Theorem 11.1, v=1 branch, with the hypothesis
on an actual native relative nef neighborhood of the original full
retained marked surface. The actual arbitrary-real Picard nef
equivalence and exact Fin4 readback feed the existing compact-uniform
asymptotic cone theorem. No new center/direction VG assumption or
rank computation is made. -/
namespace BiranII.OriginalClusterNativeNefVOneAsymptotic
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
open BiranII.OriginalFullRetainedRealWeightReadback
open Filter Topology
theorem actual_original_cluster_native_nef_v_one_asymptotic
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
    (x : EPI.Quartet.Asymptotic.Input I J)
    (hx : x ∈ BiranII.positiveSphere (Labels I J))
    (hExcess : ∀ j, 0 < EPI.Quartet.Asymptotic.excess (EPI.Quartet.Asymptotic.transform x) j)
    (hMargin : EPI.Quartet.Asymptotic.kappa (EPI.Quartet.Asymptotic.transform x) + 2 <
      ∑ j, EPI.Quartet.Asymptotic.excess (EPI.Quartet.Asymptotic.transform x) j) :
    let RetJ := FullRetJ J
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
      let Geo (y : EPI.Quartet.Asymptotic.Input I J) : Prop :=
        NativeRetainedRealNef k hdim
          (originalFiniteTwoStageRealClass p mR hCart₁ hCart₂ 1
            (actualFullProperWeight y) (actualFullNearWeight y))
      (∀ᶠ y in 𝓝[EPI.Quartet.Asymptotic.slice (Labels I J)]
          (EPI.Quartet.Asymptotic.transform x), Geo y) →
      ∀ (L : Type v) [Field L] [CharZero L],
        ∃ U : Set (EPI.Quartet.Asymptotic.Input I J), x ∈ U ∧ BiranII.asymptoticCone L U := by
  classical
  intro RetJ Ret ιR I₁ Y β₁ π m mR I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hIff⟩ :=
    actual_original_cluster_retained_real_nef_equivalence p hp o s hs a e hKeep hOther
      hCoe hRatio (fun _ => true)
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative L fL chL
  let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
  have hNeighborhood : EPI.Quartet.Asymptotic.Neighborhood p o (EPI.Quartet.Asymptotic.transform x) := by
    unfold EPI.Quartet.Asymptotic.Neighborhood
    filter_upwards [hNative,self_mem_nhdsWithin] with y hN hSlice
    obtain ⟨_hNear,hStrict,hEffective⟩ :=
      (hIff 1 (actualFullProperWeight y) (actualFullNearWeight y)).mp hN
    refine ⟨?_,?_⟩
    · intro j
      have hB : (∑ r : FullRet J, actualFullNearWeight y r *
          ((if r.1.val=j then (1 : ℤ) else 0) : ℝ)) ≤ y (.inr (j,0)) := by
        simpa only [Sum.inr.injEq,actualFullProperWeight,Sum.elim_inr] using hStrict (.inr j)
      have hS := actual_original_full_retained_real_near_indicator y j
      rw [hS] at hB
      exact sub_nonneg.mpr hB
    · intro b z d hEff
      have hSupported : Criteria.Supported z (fun _ => true) := by
        intro j hj
        cases hj
      have hA := hEffective b z hSupported d hEff
      have hBound : EPI.Quartet.Asymptotic.pair y (Criteria.vector b z) ≤ (d : ℝ) := by
        rw [actual_original_full_retained_real_pair]
        simpa only [one_mul] using hA
      have hPos : 0 ≤ EPI.Quartet.Asymptotic.pair y (Criteria.vector b z) := by
        unfold EPI.Quartet.Asymptotic.pair
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hSlice.2 i) (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ hPos hBound 2
  exact EPI.Quartet.Asymptotic.open_nef k L p o hp hx hExcess hMargin hNeighborhood

end
end BiranII.OriginalClusterNativeNefVOneAsymptotic
