import BiranIINativePositiveLineMovingDivisor
import BiranIINativeChosenMovingPrimeIntersections
import BiranIIOriginalClusterNativeMovingCoordinates
import BiranIIOriginalClusterNativeMovingDegreeHZero
import BiranIIOriginalFiniteTwoStageNativeEulerLinearForm
import BiranIIOriginalFiniteTwoStageNativeMovingRealBounds

/-! All native data in the moving-part estimate, on the same original
full X and the same given signed line L. This obtains the actual
fixed-free line M=D-F, native h⁰ equality, actual nonnegative integral
total coordinates, its true self-intersection and Euler linear form,
and 0≤P(M)≤P(L) for the actual original native real nef P. No general
moving-member estimate is asserted here. -/
namespace BiranII.OriginalClusterNativeMovingData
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

theorem actual_original_cluster_native_moving_data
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
      ∀ (aV : I ⊕ J → ℝ) (aH : J × Fin 3 → ℝ),
      let N := originalFiniteTwoStageRealClass p m hCart₁ hCart₂ 1 aV aH
      (∀ η : CodimensionOnePoint X,
        0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
      ∀ (d : ℕ) (u : I ⊕ J → ℤ) (v : J × Fin 3 → ℤ)
        (L : InvertibleSheaf X), LineBundleClass.mk L = C (d : ℤ) u v →
        0 < Module.finrank k Γ(L.obj,⊤) →
        ∃ (D F : SchemeWeilDivisor X) (dM : ℕ) (uM : I ⊕ J → ℕ) (vM : J × Fin 3 → ℕ),
          let M : InvertibleSheaf X := EPI.NativeMovingCartierPrimeAvoidance.actualMovingLine (D-F)
          0 ≤ F ∧ F ≤ D ∧
          (weilToLineBundleClassHom X D).toMul = LineBundleClass.mk L ∧
          LineBundleClass.mk M = C (dM : ℤ) (fun i => (uM i : ℤ)) (fun r => (vM r : ℤ)) ∧
          (∀ η : CodimensionOnePoint X, ∃ z : Γ(M.obj,⊤),
            (η : X) ∈ M.obj.nonvanishingLocus z) ∧
          Module.finrank k Γ(M.obj,⊤) = Module.finrank k Γ(L.obj,⊤) ∧
          Module.finrank k Γ(L.obj,⊤) ≤ BiranII.tri (dM+1) ∧
          dM ≤ d ∧
          (0 ≤ classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) ∧
            classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) =
              (dM : ℤ)*(dM : ℤ) - (∑ i, (uM i : ℤ)*(uM i : ℤ)) -
                ∑ r, (vM r : ℤ)*(vM r : ℤ)) ∧
          eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) =
            3*(dM : ℤ) - (∑ i, (uM i : ℤ)) - ∑ r, (vM r : ℤ) ∧
          (0 ≤ (dM : ℝ) - (∑ i, aV i*(uM i : ℝ)) - ∑ r, aH r*(vM r : ℝ) ∧
            (dM : ℝ) - (∑ i, aV i*(uM i : ℝ)) - ∑ r, aH r*(vM r : ℝ) ≤
              (d : ℝ) - (∑ i, aV i*(u i : ℝ)) - ∑ r, aH r*(v r : ℝ)) := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hCoords⟩ :=
    actual_original_cluster_native_moving_coordinates p hp o s a e hKeep hCoe hRatio
  obtain ⟨hbase,hInj,_hInt,_hNoeth,_hFact,_hC₁,_hC₂,_ηS,_ηF,_hStrict,_hNear,_hPrime⟩ :=
    actual_original_labelled_cluster_prime_total_coordinates p hp
      (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h) o s a e hKeep hCoe hRatio
  obtain ⟨_i,_n,_p,_f,_dim,_ca,_cb,hBound⟩ :=
    actual_original_cluster_native_moving_degree_hzero p hp o s hs a e hKeep hOther hCoe hRatio
  obtain ⟨_i',_p',_f',_dim',_ca',_cb',hLambda⟩ :=
    actual_original_finite_two_stage_native_euler_linear_form p hp m hbase hInj
  obtain ⟨_i'',_p'',_f'',_dim'',_n'',_ca'',_cb'',hReal⟩ :=
    actual_original_finite_two_stage_native_moving_real_bounds p hp m hbase hInj
  obtain ⟨_ha,_hb,hPair⟩ :=
    actual_original_finite_two_stage_signed_picard_intersection p hp m hbase hInj
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX C aV aH N hNef d u v L hL hPositive
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  let _ : ∀ η : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (η : X)) :=
    fun η => IsNormalScheme.isDiscreteValuationRing_stalk η.val η.property
  obtain ⟨D,F,_hD,hF,hFD,hDClass,_hFixed,hMove,hNoFixed,hH₀⟩ :=
    actual_native_positive_line_moving_divisor k L hPositive
  let M : InvertibleSheaf X := EPI.NativeMovingCartierPrimeAvoidance.actualMovingLine (D-F)
  let c := weilToLineBundleClassHom X
  have hD' : (c D).toMul = LineBundleClass.mk L := congrArg Additive.toMul hDClass
  have hD'' : (c D).toMul = C (d : ℤ) u v := hD'.trans hL
  have hMS := actual_native_chosen_moving_prime_intersections k hdim (D-F)
    (sub_nonneg.mpr hFD) hMove
  obtain ⟨dM,uM,vM,hMc,hDM,_hSqNumeric⟩ :=
    hCoords D F hF hFD hMS.1 hMS.2 d u v hD''
  have hMClass : LineBundleClass.mk M = (c (D-F)).toMul := by
    have h := weilToLineBundleClassHom_toWeilDivisor
      (equivCartierDivisorOfUniqueFactorizationMonoid (D-F))
    rw [toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid] at h
    exact (congrArg Additive.toMul h).symm
  have hM' : LineBundleClass.mk M = C (dM : ℤ) (fun i => (uM i : ℤ)) (fun r => (vM r : ℤ)) :=
    hMClass.trans hMc
  have hH' : Module.finrank k Γ(M.obj,⊤) = Module.finrank k Γ(L.obj,⊤) := hH₀
  have hPlane : Module.finrank k Γ(L.obj,⊤) ≤ BiranII.tri (dM+1) := by
    rw [← hH',← betti_zero k M,hM']
    exact hBound dM uM vM
  have hSq : 0 ≤ classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) := by
    rw [hMClass]
    exact hMS.2
  have hQ : classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) =
      (dM : ℤ)*(dM : ℤ) - (∑ i, (uM i : ℤ)*(uM i : ℤ)) -
        ∑ r, (vM r : ℤ)*(vM r : ℤ) := by
    rw [hM']
    exact hPair (dM : ℤ) (dM : ℤ) (fun i => (uM i : ℤ)) (fun i => (uM i : ℤ))
      (fun r => (vM r : ℤ)) (fun r => (vM r : ℤ))
  have hK : eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) =
      3*(dM : ℤ) - (∑ i, (uM i : ℤ)) - ∑ r, (vM r : ℤ) := by
    rw [hM']
    exact hLambda dM uM vM
  have hS := hReal aV aH hNef D F hF hFD (d : ℤ) (dM : ℤ)
    u (fun i => (uM i : ℤ)) v (fun r => (vM r : ℤ)) hD'' hMc
  exact ⟨D,F,dM,uM,vM,hF,hFD,hD',hM',hNoFixed,hH₀,hPlane,hDM,
    ⟨hSq,hQ⟩,hK,hS⟩
end
end BiranII.OriginalClusterNativeMovingData
