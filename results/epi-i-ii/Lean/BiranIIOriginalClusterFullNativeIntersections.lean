import BiranIIOriginalClusterSignedDegreeEndpointFamily
import BiranIIOriginalFullRetainedRealWeightReadback
import BiranIIOriginalLabelledClusterPrimeTotalCoordinates
import BiranIIOriginalClusterRetainedRealLinearTests

/-! The real nef test on the literal full original marked scheme of
the signed degree endpoint family. No change of index scheme: the
strict exceptional test uses the original labelled codimension-one
prime, and an effective plane system is read on its actual native
line. The two inequalities are then the original asymptotic
Intersections on the exact same marked p,o. -/
namespace BiranII.OriginalClusterFullNativeIntersections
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

open BiranII.OriginalClusterSignedDegreeEndpointFamily
open BiranII.OriginalClusterSignedDegreeRows
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open EPI.Quartet.Asymptotic

private def fullRetPairEquiv (J : Type z) : FullRet J ≃ J × Fin 3 where
  toFun r := (r.1.val,r.2)
  invFun r := (⟨r.1,rfl⟩,r.2)
  left_inv _r := Prod.ext (Subtype.ext rfl) rfl
  right_inv _ := rfl

private theorem full_plain_real_pair (y : EPI.Quartet.Asymptotic.Input I J)
    (b : I → ℕ) (w : J → Orders) :
    EPI.Quartet.Asymptotic.pair y (Criteria.vector b w) =
      (∑ i : I ⊕ J, actualFullProperWeight y i *
        ((Sum.elim b (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ)) +
      ∑ r : J × Fin 3, y (.inr (r.1,r.2.succ)) * (originalClusterNearWeight w r : ℝ) := by
  rw [actual_original_full_retained_real_pair]
  congr 1
  let f (r : J × Fin 3) := y (.inr (r.1,r.2.succ)) * (originalClusterNearWeight w r : ℝ)
  exact (fullRetPairEquiv J).sum_comp f

omit [Fintype I] in
private theorem full_plain_real_near_indicator (y : EPI.Quartet.Asymptotic.Input I J)
    (j : J) [DecidableEq J] :
    (∑ r : J × Fin 3, y (.inr (r.1,r.2.succ)) *
      ((if r.1=j then (1 : ℤ) else 0) : ℝ)) = spread y j := by
  let f (r : J × Fin 3) := y (.inr (r.1,r.2.succ)) *
    ((if r.1=j then (1 : ℤ) else 0) : ℝ)
  exact ((fullRetPairEquiv J).sum_comp f).symm.trans
    (actual_original_full_retained_real_near_indicator y j)

theorem actual_original_cluster_full_native_intersections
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
      ∀ y : EPI.Quartet.Asymptotic.Input I J,
        y ∈ EPI.Quartet.Asymptotic.slice (EPI.Quartet.Cluster.Labels I J) →
        let aV := actualFullProperWeight y
        let aH (r : J × Fin 3) := y (.inr (r.1,r.2.succ))
        let N := originalFiniteTwoStageRealClass p m hCart₁ hCart₂ 1 aV aH
        BiranII.OriginalClusterRetainedGeometricNef.NativeRetainedRealNef k hdim N →
        EPI.Quartet.Asymptotic.Intersections p o y := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hFam⟩ :=
    actual_original_cluster_signed_degree_endpoint_family p hp o s hs a e
      hKeep hOther hCoe hRatio
  obtain ⟨hbase,hInj,_hInt,_hNoeth,_hFact,_hCart₁,_hCart₂,ηS,_ηF,hStrict,_hNear,_hPrime⟩ :=
    actual_original_labelled_cluster_prime_total_coordinates p hp
      (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h) o s a e hKeep hCoe hRatio
  obtain ⟨_hInt',_hProj',_hFact',_hDim,_hCart₁',_hCart₂',hPair⟩ :=
    actual_original_finite_two_stage_real_intersection p hp m hbase hInj
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX y hy aV aH N hnef
  let C := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
  let _ : DecidableEq (J × Fin 3) := Classical.decEq (J × Fin 3)
  have hPair' (d : ℤ) (nV : I ⊕ J → ℤ) (nH : J × Fin 3 → ℤ) :
      B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C d nV nH)) =
        (d : ℝ) - (∑ i, aV i*(nV i : ℝ)) - ∑ r, aH r*(nH r : ℝ) := by
    have h := hPair 1 aV aH d nV nH
    simpa only [one_mul] using h
  constructor
  · intro j
    let a (i : I ⊕ J) : ℤ := if i = .inr j then -1 else 0
    let b (r : J × Fin 3) : ℤ := if (Sum.inr r.1 : I ⊕ J) = .inr j then 1 else 0
    have hC : primeDivisorClass (ηS (.inr j)) = C 0 a b := (hStrict (.inr j)).2
    have h := hnef (ηS (.inr j))
    change 0 ≤ B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass (ηS (.inr j)))) at h
    rw [hC,hPair'] at h
    have hV : (∑ i, aV i*(a i : ℝ)) = -(aV (.inr j)) := by
      simp [a,mul_ite]
    have hH : (∑ r, aH r*(b r : ℝ)) = spread y j := by
      calc
        _ = ∑ r : J × Fin 3, y (.inr (r.1,r.2.succ)) *
            ((if r.1=j then (1 : ℤ) else 0) : ℝ) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          have ha : aH r = y (.inr (r.1,r.2.succ)) := rfl
          have hb : b r = (if r.1=j then (1 : ℤ) else 0) := by
            by_cases hEq : r.1=j
            · simp [b,hEq]
            · simp [b,hEq]
          refine congrArg₂ (fun (u v : ℝ) => u*v) ha ?_
          by_cases hj : r.1=j <;> simp [hb,hj]
        _ = _ := full_plain_real_near_indicator y j
    rw [hV,hH] at h
    change 0 ≤ (0 : ℝ) - (-y (.inr (j,0))) - spread y j at h
    unfold excess
    linarith only [h]
  · intro n w d heff
    obtain ⟨f,hfnz,hf⟩ := heff
    let nH (r : J × Fin 3) : ℤ := originalClusterNearWeight w r
    have hnH : ∀ r, -1 ≤ nH r := fun r => (by
      change (-1 : ℤ) ≤ (originalClusterNearWeight w r : ℤ)
      exact le_trans (by decide) (Nat.cast_nonneg _))
    obtain ⟨M,hRows,_⟩ := hFam n (fun j => (w j).l) nH hnH
    have hRow := hRows d
    unfold ActualSignedDegreeRow at hRow
    obtain ⟨_hClass,_hFrame,hSections,_hFin,_hHigher,_hχ,hNeg,_hPos⟩ := hRow
    have hw : (fun j => (⟨(w j).l,(nH (j,0)).toNat,(nH (j,1)).toNat,
        (nH (j,2)).toNat⟩ : Orders)) = w := by
      funext j
      cases h : w j
      simp [nH,originalClusterNearWeight,h]
    rw [hw] at hSections
    have hn : 0 ≤ (d : ℝ) -
        (∑ i, aV i*((Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ)) -
        ∑ r, aH r*(originalClusterNearWeight w r : ℝ) := by
      by_contra! hbad
      have hNeg' : 1 * (d : ℝ) -
          (∑ i, aV i*((Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ)) -
          ∑ r, aH r*(nH r : ℝ) < 0 := by
        simpa only [one_mul,nH,Int.cast_natCast] using hbad
      obtain ⟨hZero,_⟩ := hNeg 1 aV aH hnef hNeg'
      obtain ⟨E⟩ := hSections
      let _ : Subsingleton Γ((M d).obj,⊤) := hZero
      have h := Subsingleton.elim (E.symm (⟨f,hf⟩ : planeSystem p n o d w)) 0
      have hz := congrArg E h
      simp only [LinearEquiv.apply_symm_apply,map_zero] at hz
      exact hfnz (congrArg Subtype.val hz)
    have hW := full_plain_real_pair y n w
    have hBound : EPI.Quartet.Asymptotic.pair y (Criteria.vector n w) ≤ (d : ℝ) := by
      rw [hW]
      change (∑ i, aV i*((Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ)) +
        ∑ r, aH r*(originalClusterNearWeight w r : ℝ) ≤ _
      linarith only [hn]
    have hPos : 0 ≤ EPI.Quartet.Asymptotic.pair y (Criteria.vector n w) := by
      unfold EPI.Quartet.Asymptotic.pair
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hy.2 i) (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ hPos hBound 2

end
end BiranII.OriginalClusterFullNativeIntersections
