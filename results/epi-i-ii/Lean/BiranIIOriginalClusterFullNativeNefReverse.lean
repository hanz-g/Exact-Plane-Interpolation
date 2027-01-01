import BiranIIOriginalClusterSignedDegreeRows
import BiranIIOriginalFullRetainedRealWeightReadback
import BiranIIOriginalLabelledClusterPrimeTotalCoordinates
import BiranIIOriginalClusterRetainedRealLinearTests

/-! Converse real-nef test on the literal FULL original marked scheme, not a reindexed retained-subtype scheme. Every actual codimension-one prime is either one of the original two exceptional rosters or has a nonnegative plane-coordinate class. Its actual native line and a genuine zero section supply the original effective polynomial, giving the reverse nef implication on the same X. -/
namespace BiranII.OriginalClusterFullNativeNefReverse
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

theorem actual_original_cluster_full_native_nef_of_intersections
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
        EPI.Quartet.Asymptotic.Intersections p o y →
        BiranII.OriginalClusterRetainedGeometricNef.NativeRetainedRealNef k hdim N := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hRows⟩ :=
    actual_original_cluster_signed_degree_rows p hp o s hs a e hKeep hOther hCoe hRatio
  obtain ⟨hbase,hInj,_hInt,_hNoeth,_hFact,_hCart₁,_hCart₂,ηS,ηF,hStrict,hNear,hOtherPrime⟩ :=
    actual_original_labelled_cluster_prime_total_coordinates p hp
      (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h) o s a e hKeep hCoe hRatio
  obtain ⟨_hInt',_hProj',_hFact',_hDim,_hCart₁',_hCart₂',hPair⟩ :=
    actual_original_finite_two_stage_real_intersection p hp m hbase hInj
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX y hy aV aH N hI η
  let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
  let _ : DecidableEq (J × Fin 3) := Classical.decEq (J × Fin 3)
  let C := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂
  let B := (classIntersectionForm k hdim).baseChange ℝ
  change 0 ≤ B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
  have hY (r : EPI.Quartet.Cluster.Labels I J) : 0 ≤ y r := hy.2 r
  have hPair' (d : ℤ) (bV : I ⊕ J → ℤ) (bH : J × Fin 3 → ℤ) :
      B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C d bV bH)) =
        (d : ℝ) - (∑ i, aV i*(bV i : ℝ)) - ∑ r, aH r*(bH r : ℝ) := by
    have h := hPair 1 aV aH d bV bH
    simpa only [one_mul] using h
  by_cases hS : ∃ i, η = ηS i
  · obtain ⟨i,rfl⟩ := hS
    let u (b : I ⊕ J) : ℤ := if b=i then -1 else 0
    let v (r : J × Fin 3) : ℤ := if (Sum.inr r.1 : I ⊕ J)=i then 1 else 0
    have hC : primeDivisorClass (ηS i) = C 0 u v := (hStrict i).2
    rw [hC,hPair']
    have hV : (∑ b, aV b*(u b : ℝ)) = -(aV i) := by
      simp [u,mul_ite]
    rw [hV]
    cases i with
    | inl i =>
      have hZ (r : J × Fin 3) : v r=0 := by simp [v]
      have hH : (∑ r, aH r*(v r : ℝ)) = 0 := by simp [hZ]
      rw [hH]
      change 0 ≤ (0 : ℝ) - (-y (.inl i)) - 0
      linarith only [hY (.inl i)]
    | inr j =>
      have hH : (∑ r, aH r*(v r : ℝ)) = spread y j := by
        calc
          _ = ∑ r : J × Fin 3, y (.inr (r.1,r.2.succ)) *
              ((if r.1=j then (1 : ℤ) else 0) : ℝ) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have ha : aH r = y (.inr (r.1,r.2.succ)) := rfl
            have hb : v r = (if r.1=j then (1 : ℤ) else 0) := by
              by_cases hEq : r.1=j <;> simp [v,hEq]
            refine congrArg₂ (fun (u v : ℝ) => u*v) ha ?_
            by_cases hj : r.1=j <;> simp [hb,hj]
          _ = _ := full_plain_real_near_indicator y j
      rw [hH]
      change 0 ≤ (0 : ℝ) - (-y (.inr (j,0))) - spread y j
      have hE := hI.exceptional j
      unfold excess at hE
      linarith only [hE]
  · have hNeS (i : I ⊕ J) : η ≠ ηS i := fun h => hS ⟨i,h⟩
    by_cases hF : ∃ r, η = ηF r
    · obtain ⟨r,rfl⟩ := hF
      let v (b : J × Fin 3) : ℤ := if b=r then -1 else 0
      have hC : primeDivisorClass (ηF r) = C 0 (fun _ => 0) v := (hNear r).2
      rw [hC,hPair']
      have hH : (∑ b, aH b*(v b : ℝ)) = -(aH r) := by
        simp [v,mul_ite]
      rw [hH]
      simp only [Int.cast_zero,mul_zero,Finset.sum_const_zero,sub_zero,zero_sub,neg_neg]
      exact hY (.inr (r.1,r.2.succ))
    · have hNeF (r : J × Fin 3) : η ≠ ηF r := fun h => hF ⟨r,h⟩
      obtain ⟨d,bV,bH,hη⟩ := hOtherPrime η hNeS hNeF
      let n (i : I) := bV (.inl i)
      let nV (j : J) := bV (.inr j)
      let nH (r : J × Fin 3) : ℤ := bH r
      let w (j : J) : Orders := ⟨nV j,bH (j,0),bH (j,1),bH (j,2)⟩
      have hnH (r : J × Fin 3) : -1 ≤ nH r :=
        le_trans (by decide : (-1 : ℤ) ≤ 0) (Nat.cast_nonneg _)
      obtain ⟨M,hM⟩ := hRows n nV nH hnH
      have hD := hM d
      obtain ⟨hClass,_hFrames,hLin,_hRest⟩ := hD
      have hC : mk (M d) = C (d : ℤ)
          (fun i => ((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ)) nH := hClass
      have hv : (Sum.elim n nV : I ⊕ J → ℕ) = bV := by
        funext i
        cases i <;> rfl
      rw [hv] at hC
      have hηC : primeDivisorClass η = C (d : ℤ) (fun i => (bV i : ℤ)) (fun r => (bH r : ℤ)) := hη
      have hMη : mk (M d) = primeDivisorClass η := hC.trans hηC.symm
      have hEquiv : Nonempty (Γ((M d).obj,⊤) ≃ₗ[k] planeSystem p n o d w) := by
        simpa only [nH,Int.toNat_natCast] using hLin
      obtain ⟨E⟩ := hEquiv
      let K : X.IdealSheafData := vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
      have hK : K.IsEffectiveCartier := isEffectiveCartier_vanishingIdeal_closure_singleton η.property
      have hKPrime : (mk hK.toInvertibleSheaf)⁻¹ = primeDivisorClass η :=
        (primeDivisorClass_def η).symm
      have hKClass : mk hK.toInvertibleSheaf = (mk (M d))⁻¹ := by
        have hInv := congrArg Inv.inv (hKPrime.trans hMη.symm)
        simpa only [inv_inv] using hInv
      obtain ⟨σ,hσ,_hZero⟩ := ((M d).exists_ne_zero_zeroIdealSheaf_eq_iff K).mpr ⟨hK,hKClass⟩
      let f : planeSystem p n o d w := E σ
      have hf : (f : R k) ≠ 0 := by
        intro h
        have hf0 : f=0 := Subtype.ext h
        exact hσ (E.injective (hf0.trans (map_zero E).symm))
      have hEff := hI.effective n w d ⟨f.val,hf,f.property⟩
      have hPN : 0 ≤ EPI.Quartet.Asymptotic.pair y (Criteria.vector n w) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hY i) (Nat.cast_nonneg _))
      have hBound := (sq_le_sq₀ hPN (Nat.cast_nonneg d)).mp hEff
      rw [full_plain_real_pair] at hBound
      have hVeq : (Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) = bV := hv
      have hHeq (r : J × Fin 3) : originalClusterNearWeight w r=bH r := by
        rcases r with ⟨j,i⟩
        fin_cases i <;> rfl
      rw [hVeq] at hBound
      simp_rw [hHeq] at hBound
      change (∑ i, aV i*(bV i : ℝ)) + ∑ r, aH r*(bH r : ℝ) ≤ (d:ℝ) at hBound
      rw [hηC,hPair']
      push_cast
      linarith only [hBound]

end
end BiranII.OriginalClusterFullNativeNefReverse
