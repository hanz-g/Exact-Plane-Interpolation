import BiranIIOriginalClusterFullNativeIntersections
import EPI.CapSorted
import BiranIIOriginalFiniteFin3OrdinaryVeryGeneralHZero

/-! Paper II, Corollary 11.5, actual native geometric form. The numerically sorted input has the
actual original full marked X with all three ordered directions. Its relative native nef
neighborhood gives the numerical intersection tests by the strict original prime and section
readback. This invokes the existing κ-free degree route, including N=35,36; no Lemma 11.3
moving-part estimate or κ positivity assumption. The resulting exact dimensions hold on one
actual ordinary very-general marked blowup for every compact subregion and all degrees. -/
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
theorem actual_original_native_sorted_cap_exact
    (y : Fin N → ℝ) (hN : 35 ≤ N)
    (hSq : ∑ i, y i^2 = 1) (hSum : Real.sqrt ((N : ℝ)-1) < ∑ i, y i)
    (p : (Fin (N%4)) ⊕ (Fin (N/4)) → k × k) (hp : Function.Injective p)
    (o : (Fin (N/4)) → Cluster k) (s : (Fin (N/4)) → R k) (hs : ∀ j, s j ≠ 0)
    (a : ∀ _j : (Fin (N/4)), Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : (Fin (N/4))) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hOther : ∀ (j : (Fin (N/4))) (b : (Fin (N%4)) ⊕ (Fin (N/4))), b ≠ .inr j → s j ∈ markedIdeal (p b))
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : (Fin (N/4))) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i))
    (F : Type w) [Field F] [CharZero F] [Uncountable F] :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : (Fin (N/4)) × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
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
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hInter⟩ :=
    actual_original_cluster_full_native_intersections p hp o s hs a e
      hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  have hNumerical : Neighborhood p o (transform (y ∘ Cap.arrange y)) := by
    unfold Neighborhood
    filter_upwards [hNative,self_mem_nhdsWithin] with z hz hSlice
    exact hInter z hSlice hz
  obtain ⟨U,hyU,hCone⟩ := Cap.exact_cap hN hSq hSum p o hp hNumerical F
  obtain ⟨P,_hFirst,hP,hAll⟩ :=
    exists_one_actual_original_Fin3_very_general_all_systems F (ι := Fin N)
  refine ⟨U,hyU,hCone,P,hP,hAll,?_⟩
  intro Out ovOut Q hQ hSub
  let _ : Out.Over (Spec (CommRingCat.of F)) := ovOut
  obtain ⟨M,hM⟩ := hCone.2 Q hQ hSub
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro v hv hV d
  have hPdir : unitOrder (realOrders v) ∈ positiveSphere (Fin N) := hCone.1.1 (hSub hv)
  have hPos (i : Fin N) : 0 < v i := by
    by_contra h
    have hz : v i = 0 := Nat.eq_zero_of_not_pos h
    have hp' := hPdir.1 i
    change 0 < (v i : ℝ) / BiranII.radius (realOrders v) at hp'
    rw [hz,Nat.cast_zero,zero_div] at hp'
    exact (lt_irrefl 0) hp'
  have hExact : genericExact F v (d+1) :=
    hM v hPos ((le_max_right _ _).trans hV) hv d
  exact (hAll v d).2.2.2 hExact

end
end BiranII.OriginalNativeSortedCapExact
