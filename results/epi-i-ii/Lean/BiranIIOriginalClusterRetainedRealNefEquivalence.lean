import BiranIIOriginalClusterRetainedGeometricNef
import BiranIIOriginalLabelledClusterPrimeTotalCoordinates

/-! The original marked retained clustered surface: all real-weight native nef
inequalities are equivalent to the three exact linear tests. In particular the polynomial
PlaneNef criterion is equivalent to the literal real native
intersection-nonnegativity against every integral prime divisor.
The reverse implication uses actual classified primes and existence of
sections in their actual Picard class, not an assumed plane-curve
classification. The intermediate native comparison is valid also for
omitted zero orders. -/
namespace BiranII.OriginalClusterRetainedNefEquivalence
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
open BiranII.NativeRealWeilIntersection
open TauCeti TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
open scoped TensorProduct


open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates


theorem actual_original_cluster_retained_real_nef_equivalence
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
      let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
      ∀ (R₀ : ℝ) (aV : I ⊕ J → ℝ) (aH : Ret → ℝ),
        let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
          originalFiniteTwoStageRealClass p mR hCart₁ hCart₂ R₀ aV aH
        (∀ η : CodimensionOnePoint X, 0 ≤
          (classIntersectionForm k hdim).baseChange ℝ N
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) ↔
        (∀ r : Ret, 0 ≤ aH r) ∧
        (∀ i : I ⊕ J,
          (∑ r : Ret, aH r *
            ((if (Sum.inr r.1.val : I ⊕ J)=i then (1 : ℤ) else 0) : ℝ)) ≤ aV i) ∧
        (∀ (b : I → ℕ) (y : J → Orders), Criteria.Supported y keep →
          ∀ d : ℕ, Criteria.EffectiveAt b o y p d →
            (∑ i : I ⊕ J, aV i * ((Sum.elim b (fun j => (y j).l) : I ⊕ J → ℕ) i : ℝ)) +
              (∑ r : Ret, aH r * (originalClusterNearWeight y (ιR r) : ℝ)) ≤ R₀*(d : ℝ)) := by
  classical
  intro RetJ Ret ιR I₁ Y β₁ π m mR I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hTests⟩ :=
    actual_original_cluster_retained_real_linear_tests p hp o s hs a e hKeep hOther hCoe hRatio keep
  let _ : IsIntegral X := hInt
  let _ : IsNoetherian X := hNoeth
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  let label (j : RetJ) : I ⊕ J := .inr j.val
  have hLabel : Function.Injective label := fun _ _ h => Subtype.ext (Sum.inr.inj h)
  obtain ⟨hbase,hInj,_hi,_hn,_hf,_hc₁,_hc₂,ηS,ηF,hStrict,hNear,hOtherPrime⟩ :=
    actual_original_labelled_cluster_prime_total_coordinates p hp label hLabel
      (fun j => o j.val) (fun j => s j.val) (fun j => a j.val) (fun j i => e j.val i)
      (fun j => hKeep j.val) (fun j i f => hCoe j.val i f) (fun j i => hRatio j.val i)
  obtain ⟨_hI,_hP,_hF,_hDim,_hCart₁',_hCart₂',hPair⟩ :=
    actual_original_finite_two_stage_real_intersection p hp mR hbase hInj
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX dec R₀ aV aH N
  let _ : DecidableEq (I ⊕ J) := dec
  let _ : DecidableEq Ret := Classical.decEq Ret
  let C := originalFiniteTwoStageSignedClass p mR hCart₁ hCart₂
  let B := (classIntersectionForm k hdim).baseChange ℝ
  have hPair' (d : ℤ) (a : I ⊕ J → ℤ) (b : Ret → ℤ) :
      B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C d a b)) =
        R₀*(d : ℝ) - (∑ i, aV i*(a i : ℝ)) - ∑ r, aH r*(b r : ℝ) :=
    hPair R₀ aV aH d a b
  have hPairNear (r : Ret) :
      B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass (ηF r))) = aH r := by
    let t (j : Ret) : ℤ := @ite ℤ (j=r) (Classical.decEq Ret j r) (-1) 0
    have hC : primeDivisorClass (ηF r) = C 0 (fun _ => 0) t := by
      have hC' := (hNear r).2
      change primeDivisorClass (ηF r) = C 0 (fun _ => 0) t at hC'
      exact hC'
    rw [hC,hPair']
    have ht : (∑ j, aH j*(t j : ℝ)) = -(aH r) := by
      simp [t,mul_ite]
    rw [ht]
    simp only [Int.cast_zero,mul_zero,Finset.sum_const_zero,sub_zero,zero_sub,neg_neg]
  refine ⟨?_,?_⟩
  · intro hnef
    refine ⟨?_,hTests R₀ aV aH hnef⟩
    intro r
    have h := hnef (ηF r)
    change 0 ≤ B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass (ηF r))) at h
    rw [hPairNear] at h
    exact h
  · rintro ⟨hANear,hExceptional,hEffective⟩ η
    change 0 ≤ B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
    by_cases hS : ∃ i, η = ηS i
    · obtain ⟨i,rfl⟩ := hS
      let u (j : I ⊕ J) : ℤ := if j=i then -1 else 0
      let t (r : Ret) : ℤ := if label r.1=i then 1 else 0
      have hC : primeDivisorClass (ηS i) = C 0 u t := (hStrict i).2
      rw [hC,hPair']
      have hV : (∑ j, aV j*(u j : ℝ)) = -(aV i) := by
        simp [u,mul_ite]
      rw [hV]
      simp only [Int.cast_zero,mul_zero,zero_sub,neg_neg]
      have hT : (∑ r : Ret, aH r*(t r : ℝ)) =
          ∑ r : Ret, aH r * (if (Sum.inr r.1.val : I ⊕ J)=i then ((1 : ℤ) : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hE : (Sum.inr r.1.val : I ⊕ J)=i <;> simp [t,label,hE]
      have hE : (∑ r : Ret, aH r*(t r : ℝ)) ≤ aV i := by
        rw [hT]
        exact hExceptional i
      linarith only [hE]
    · have hNeS (i : I ⊕ J) : η ≠ ηS i := fun h => hS ⟨i,h⟩
      by_cases hF : ∃ r, η = ηF r
      · obtain ⟨r,rfl⟩ := hF
        rw [hPairNear]
        exact hANear r
      · have hNeF (r : Ret) : η ≠ ηF r := fun h => hF ⟨r,h⟩
        obtain ⟨d,bV,bH,hη⟩ := hOtherPrime η hNeS hNeF
        let bb (i : I) : ℕ := bV (.inl i)
        let yH (r : J × Fin 3) : ℕ :=
          if h : keep r.1 = true then bH (⟨r.1,h⟩,r.2) else 0
        let y (j : J) : Orders := ⟨bV (.inr j),yH (j,0),yH (j,1),yH (j,2)⟩
        have hYR (r : Ret) : yH (ιR r) = bH r := by
          rcases r with ⟨⟨j,hj⟩,i⟩
          simp [yH,ιR,hj]
        have hYoff (r : J × Fin 3) (h : keep r.1 = false) : yH r = 0 := by simp [yH,h]
        have hNY (r : J × Fin 3) : originalClusterNearWeight y r = yH r := by
          rcases r with ⟨j,i⟩
          fin_cases i <;> rfl
        have hSupportY : Criteria.Supported y keep := by
          intro j hj
          change yH (j,0) + yH (j,1) + yH (j,2) = 0
          simp [hYoff (j,0) hj,hYoff (j,1) hj,hYoff (j,2) hj]
        obtain ⟨_,_,_,_,hRep,hRows⟩ :=
          actual_original_cluster_retained_planeSystem p hp o s hs a e hKeep hOther hCoe hRatio
            bb (fun j => bV (.inr j)) yH d keep hYoff
        obtain ⟨M,hM,_⟩ := hRep
        obtain ⟨E⟩ := hRows M hM
        have hVeq : (fun i : I ⊕ J =>
            ((Sum.elim bb (fun j => bV (.inr j)) : I ⊕ J → ℕ) i : ℤ)) = (fun i => (bV i : ℤ)) := by
          funext i
          cases i <;> rfl
        have hHeq : (fun r : Ret => (yH (ιR r) : ℤ)) = (fun r => (bH r : ℤ)) :=
          funext (fun r => congrArg (fun j : ℕ => (j : ℤ)) (hYR r))
        have hM' : mk M = C (d : ℤ)
            (fun i => ((Sum.elim bb (fun j => bV (.inr j)) : I ⊕ J → ℕ) i : ℤ))
            (fun r => (yH (ιR r) : ℤ)) := hM
        rw [hVeq,hHeq] at hM'
        have hηC : primeDivisorClass η = C (d : ℤ) (fun i => (bV i : ℤ)) (fun r => (bH r : ℤ)) := hη
        have hMη : mk M = primeDivisorClass η := hM'.trans hηC.symm
        let K : X.IdealSheafData :=
          vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
        have hK : K.IsEffectiveCartier :=
          isEffectiveCartier_vanishingIdeal_closure_singleton η.property
        have hKPrime : (mk hK.toInvertibleSheaf)⁻¹ = primeDivisorClass η :=
          (primeDivisorClass_def η).symm
        have hKClass : mk hK.toInvertibleSheaf = (mk M)⁻¹ := by
          have hInv := congrArg Inv.inv (hKPrime.trans hMη.symm)
          simpa only [inv_inv] using hInv
        obtain ⟨σ,hσ,_hZero⟩ := (M.exists_ne_zero_zeroIdealSheaf_eq_iff K).mpr
          ⟨hK,hKClass⟩
        let f : planeSystem p bb o d y := E σ
        have hf : (f : R k) ≠ 0 := by
          intro h
          have hf0 : f = 0 := Subtype.ext h
          exact hσ (E.injective (hf0.trans (map_zero E).symm))
        have hEff := hEffective bb y hSupportY d ⟨f.val,hf,f.property⟩
        have hv : (Sum.elim bb (fun j => (y j).l)) = bV := by
          funext i
          cases i <;> rfl
        rw [hv] at hEff
        simp_rw [hNY,hYR] at hEff
        rw [hηC,hPair']
        push_cast
        linarith only [hEff]

end
end BiranII.OriginalClusterRetainedNefEquivalence
