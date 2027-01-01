import BiranIIOriginalClusterRetainedRealLinearTests

/-! The original actual retained four-point clustered surface tests the
native real nef hypothesis of Paper II Theorem 10.1. Every effective
plane system uses its same literal retained line, every strict
exceptional is the actual prime class, and the real Chow intersection
is calculated in the original total-exceptional Picard coordinates.
No claim is made that the nef hypothesis holds for a particular ray. -/
namespace BiranII.OriginalClusterRetainedGeometricNef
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
universe u w z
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
open BiranII.NativeRealLineSectionIntersection
open TauCeti TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
open scoped TensorProduct


theorem actual_original_cluster_retained_geometric_nef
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
    (keep : J → Bool) :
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
      ∀ (n : I → ℕ) (w : J → Orders), Criteria.Supported w keep →
        let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
          originalFiniteTwoStageRealClass p mR hCart₁ hCart₂
            (Real.sqrt (Criteria.normSq (Criteria.vector n w) : ℝ))
            (fun b : I ⊕ J => ((Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) b : ℝ))
            (fun r : Ret => (originalClusterNearWeight w (ιR r) : ℝ))
        NativeRetainedRealNef k hdim N →
        Criteria.PlaneNef n o w keep p := by
  classical
  intro RetJ Ret ιR I₁ Y β₁ π m mR I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hTests⟩ :=
    actual_original_cluster_retained_real_linear_tests p hp o s hs a e hKeep hOther hCoe hRatio keep
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX n w hSupp N hnef
  let v (n : I → ℕ) (w : J → Orders) : I ⊕ J → ℕ := Sum.elim n (fun j => (w j).l)
  let aV (b : I ⊕ J) := (v n w b : ℝ)
  let aH (r : Ret) := (originalClusterNearWeight w (ιR r) : ℝ)
  let R₀ := Real.sqrt (Criteria.normSq (Criteria.vector n w) : ℝ)
  have hLinear := hTests R₀ aV aH hnef
  unfold OriginalRetainedLinearInequalities at hLinear
  obtain ⟨hEx,hEff⟩ := hLinear
  refine ⟨hSupp,?_,?_⟩
  · intro j
    by_cases hK : keep j = true
    · have hE : (∑ r : Ret, aH r *
          ((if r.1.val=j then (1 : ℤ) else 0) : ℝ)) ≤ ((w j).l : ℝ) := by
        have h := hEx (.inr j)
        simpa only [Sum.inr.injEq,aV,v,Sum.elim_inr] using h
      have hB := actual_original_retained_near_indicator_sum w keep j
      rw [ite_eq_left hK] at hB
      change (∑ r : Ret, aH r *
        ((if r.1.val=j then (1 : ℤ) else 0) : ℝ)) = (Criteria.near (w j) : ℝ) at hB
      rw [hB] at hE
      exact_mod_cast hE
    · have h0 : keep j = false := by
        cases h : keep j
        · rfl
        · exact (hK h).elim
      rw [hSupp j h0]
      exact Nat.zero_le _
  · intro b y hSupported d hEffPlane
    have h := hEff b y hSupported d hEffPlane
    change (∑ i, aV i*(v b y i : ℝ)) +
      ∑ r, aH r*(originalClusterNearWeight y (ιR r) : ℝ) ≤ R₀*(d : ℝ) at h
    have hp := actual_original_retained_product_real n b w y keep hSupp
    change (Criteria.product (Criteria.vector n w) (Criteria.vector b y) : ℝ) =
      (∑ i, aV i * (v b y i : ℝ)) +
        ∑ r, aH r*(originalClusterNearWeight y (ιR r) : ℝ) at hp
    apply retained_product_bound
    change (Criteria.product (Criteria.vector n w) (Criteria.vector b y) : ℝ) ≤ R₀ * (d : ℝ)
    linarith only [h,hp]


end
end BiranII.OriginalClusterRetainedGeometricNef
