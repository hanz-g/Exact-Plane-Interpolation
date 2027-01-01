import BiranIIOriginalLabelledClusterPrimeTotalCoordinates
import BiranIIOriginalFiniteTwoStagePicardCoordinates
import BiranIIOriginalFiniteTwoStageHyperplanePrimeNonnegative
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-! On the original actual full marked surface, the chosen fixed-free
moving divisor M=D−F has native nonnegative total orders, degree at most
the original D, and its native square is the actual coordinate square.
The signed orders of D are not clipped. Strict/near prime equations are
the actual original ones from the labelled native roster. -/
namespace BiranII.OriginalClusterNativeMovingCoordinates
open BiranII.OriginalClusterOfficialStrictTotalGlobal
open BiranII.OriginalClusterTotalProperCartier
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalClusterNearOfficialLocalProduct
open BiranII.NativeMarkedStrictProductGluing
open EPIPaperI.OriginalLabelledPointDisjointness
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData TopologicalSpace
open EPIOneMarkedRees BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOriginalClusterNearRegularPair
open BiranII.NativeOriginalClusterNearKernelPair
open BiranII.NativeClusterNearOwnPrincipalCentre
open BiranII.OriginalClusterActualNearOwnPrincipalCentre
open BiranII.OriginalClusterNearRefinedRadius
open BiranII.NativeClusterOfficialPairStrictProduct
open BiranII.FiniteIdealSheafOpenCover
open EPI.Incidence.Coble.BlowCenter (sheaf place contract square reesIso)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterOfficialStrictTotalClass
open BiranII.OriginalFiniteTwoStageStrictExceptionPrimeIntegrality
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.JointOrdinary
open CategoryTheory.Limits

open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalFiniteTwoStagePicardCoordinates
open BiranII.OriginalFiniteTwoStageHyperplanePrimeNonnegative
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteSecondMarkedProjectivity
open TauCeti.AlgebraicGeometry.Chow

open SchemeWeilDivisor
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates

theorem actual_original_cluster_native_moving_coordinates
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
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
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (_hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((m r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let C := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂
      let c := Scheme.CartierDivisor.weilToLineBundleClassHom X
      ∀ (D F : SchemeWeilDivisor X), 0 ≤ F → F ≤ D →
      (∀ η : CodimensionOnePoint X,
        0 ≤ classIntersectionNumber k X (c (D-F)).toMul (primeDivisorClass η)) →
      0 ≤ classIntersectionNumber k X (c (D-F)).toMul (c (D-F)).toMul →
      ∀ (d : ℕ) (u : I ⊕ J → ℤ) (v : J × Fin 3 → ℤ),
        (c D).toMul = C (d : ℤ) u v →
        ∃ (dM : ℕ) (uM : I ⊕ J → ℕ) (vM : J × Fin 3 → ℕ),
          (c (D-F)).toMul = C (dM : ℤ) (fun i => (uM i : ℤ)) (fun r => (vM r : ℤ)) ∧
          dM ≤ d ∧
          0 ≤ (dM : ℤ)*(dM : ℤ) -
            (∑ i, (uM i : ℤ)*(uM i : ℤ)) - ∑ r, (vM r : ℤ)*(vM r : ℤ) := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hbase,hInj,hInt,hNoeth,hFact,hCart₁,hCart₂,ηS,ηF,hStrict,hNear,_hPrime⟩ :=
    actual_original_labelled_cluster_prime_total_coordinates p hp
      (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h) o s a e hKeep hCoe hRatio
  let _ : IsIntegral X := hInt
  let _ : IsNoetherian X := hNoeth
  let hProj : X.IsProjectiveOver k := actual_original_finite_second_marked_projectivity p m
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  have hFD := actual_original_finite_second_marked_factorial_dimension p hp m hbase hInj
  have hdim : topologicalKrullDim X ≤ 2 := hFD.2.le
  obtain ⟨_hC₁,_hC₂,hB,hPair⟩ :=
    actual_original_finite_two_stage_picard_coordinates p hp m hbase hInj
  obtain ⟨_hi,_hn,_hf,hHpos⟩ :=
    actual_original_finite_two_stage_hyperplane_prime_nonnegative p hp m hbase hInj
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX C c D F hF hFD' hNef hSq d u v hD
  let M := D-F
  have hM : 0 ≤ M := sub_nonneg.mpr hFD'
  let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
  let _ : DecidableEq (J × Fin 3) := Classical.decEq (J × Fin 3)
  have hPair' (d d' : ℤ) (a a' : I ⊕ J → ℤ) (b b' : J × Fin 3 → ℤ) :
      classIntersectionNumber k X (C d a b) (C d' a' b') =
        d*d' - (∑ i, a i*a' i) - ∑ r, b r*b' r :=
    hPair d d' a a' b b'
  obtain ⟨⟨d₀,u₀,v₀⟩,hCoord⟩ := hB.surjective (c M).toMul
  have hC : C d₀ u₀ v₀ = (c M).toMul := hCoord
  let H : LineBundleClass X := C 1 (fun _ => 0) (fun _ => 0)
  have hH : H = LineBundleClass.pullback (β ≫ β₁) (originalPlaneHyperplaneClass k) := by
    let H' : LineBundleClass X := LineBundleClass.pullback (β ≫ β₁) (originalPlaneHyperplaneClass k)
    let E (i : I ⊕ J) : LineBundleClass X :=
      LineBundleClass.pullback β (mk (hCart₁ i).toInvertibleSheaf)
    let L (r : J × Fin 3) : LineBundleClass X := mk (hCart₂ r).toInvertibleSheaf
    change H' ^ (1 : ℤ) * (∏ i, E i ^ (0 : ℤ)) * (∏ r, L r ^ (0 : ℤ)) = H'
    simp only [zpow_one,zpow_zero,Finset.prod_const_one,mul_one]
  have hHP (η : CodimensionOnePoint X) :
      0 ≤ classIntersectionNumber k X (primeDivisorClass η) H := by
    rw [hH]
    exact hHpos η
  have hEff (E : SchemeWeilDivisor X) (hE : 0 ≤ E) :
      0 ≤ classIntersectionNumber k X (c E).toMul H := by
    change 0 ≤ classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul H
    rw [classIntersectionNumber_weilToLineBundleClassHom_left k hdim]
    exact Finsupp.sum_nonneg fun η _ => mul_nonneg ((Finsupp.le_def.mp hE) η) (hHP η)
  have hHCoord (d' : ℤ) (a' : I ⊕ J → ℤ) (b' : J × Fin 3 → ℤ) :
      classIntersectionNumber k X (C d' a' b') H = d' := by
    change classIntersectionNumber k X (C d' a' b') (C 1 (fun _ => 0) (fun _ => 0)) = _
    rw [hPair']
    simp
  have hdM : 0 ≤ d₀ := by
    have h := hEff M hM
    rw [← hC,hHCoord] at h
    exact h
  have hDcoord : classIntersectionNumber k X (c D).toMul H = (d : ℤ) := by
    rw [hD,hHCoord]
  have hMcoord : classIntersectionNumber k X (c M).toMul H = d₀ := by
    rw [← hC,hHCoord]
  have hAdd : c D = c M + c F := by
    rw [← map_add]
    congr 1
    dsimp only [M]
    abel
  have hAdd' : (c D).toMul = (c M).toMul * (c F).toMul :=
    congrArg (fun z : Additive (LineBundleClass X) => z.toMul) hAdd
  have hDeg : d₀ ≤ (d : ℤ) := by
    rw [hAdd',classIntersectionNumber_mul_left k hdim,hMcoord] at hDcoord
    linarith only [hDcoord,hEff F hF]
  have hV (r : J × Fin 3) : 0 ≤ v₀ r := by
    have h := hNef (ηF r)
    change 0 ≤ classIntersectionNumber k X (c M).toMul (primeDivisorClass (ηF r)) at h
    rw [← hC,(hNear r).2,hPair'] at h
    have hSum : (∑ t, v₀ t * (if t=r then (-1 : ℤ) else 0)) = -v₀ r := by
      simp [mul_ite]
    rw [hSum] at h
    simpa using h
  have hU (i : I ⊕ J) : 0 ≤ u₀ i := by
    have h := hNef (ηS i)
    change 0 ≤ classIntersectionNumber k X (c M).toMul (primeDivisorClass (ηS i)) at h
    rw [← hC,(hStrict i).2,hPair'] at h
    have hSum : (∑ j, u₀ j * (if j=i then (-1 : ℤ) else 0)) = -u₀ i := by
      simp [mul_ite]
    have hNonneg : 0 ≤ ∑ r : J × Fin 3,
        v₀ r * (if (Sum.inr r.1 : I ⊕ J) = i then (1 : ℤ) else 0) := by
      apply Finset.sum_nonneg
      intro r _
      exact mul_nonneg (hV r) (by split <;> omega)
    rw [hSum] at h
    linarith only [h,hNonneg]
  have hD₀ : (d₀.toNat : ℤ) = d₀ := Int.toNat_of_nonneg hdM
  have hU₀ : (fun i => ((u₀ i).toNat : ℤ)) = u₀ :=
    funext (fun i => Int.toNat_of_nonneg (hU i))
  have hV₀ : (fun r => ((v₀ r).toNat : ℤ)) = v₀ :=
    funext (fun r => Int.toNat_of_nonneg (hV r))
  have hSq' := hSq
  change 0 ≤ classIntersectionNumber k X (c M).toMul (c M).toMul at hSq'
  rw [← hC,hPair'] at hSq'
  refine ⟨d₀.toNat,fun i => (u₀ i).toNat,fun r => (v₀ r).toNat,?_,?_,?_⟩
  · rw [hD₀,hU₀,hV₀]
    exact hC.symm
  · exact_mod_cast (show (d₀.toNat : ℤ) ≤ (d : ℤ) by rw [hD₀]; exact hDeg)
  · have hu (i : I ⊕ J) : ((u₀ i).toNat : ℤ) = u₀ i :=
      Int.toNat_of_nonneg (hU i)
    have hv (r : J × Fin 3) : ((v₀ r).toNat : ℤ) = v₀ r :=
      Int.toNat_of_nonneg (hV r)
    simp only [hD₀,hu,hv]
    exact hSq'
end
end BiranII.OriginalClusterNativeMovingCoordinates
