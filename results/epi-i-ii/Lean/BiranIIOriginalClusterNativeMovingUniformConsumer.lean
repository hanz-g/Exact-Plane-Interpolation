import BiranIIOriginalClusterNativeMovingData
import BiranIIOriginalMovingCoordinateConcentration
import AuditBiranIIOriginalMovingUniformEstimateLiteral
import BiranIIOriginalFullRetainedRealWeightReadback

/-! Actual original moving estimate, conditional ONLY on the genuine
remaining all-moving-member bound on the same X. Every other input
is native and actual: same signed L, same D,F,M, degree and Euler
readback, actual real-nef P, and exact original singleton/proper/near
labels. Numerical uniform threshold is independent of all selectors.
No claim of the general moving-member bound is made here. -/
namespace BiranII.OriginalClusterNativeMovingUniformConsumer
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


open BiranII.OriginalClusterNativeMovingData
open BiranII.OriginalMovingCoordinateConcentration
open BiranII.OriginalMovingUniformEstimate
open BiranII.OriginalFullRetainedRealWeightReadback
open EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster

omit [Fintype I] [Fintype J] in
/-- The two-stage actual total coordinates are the original labels
with the proper cluster entry 0 and the three near entries Fin.succ. -/
private def originalFullLabelEquiv : ((I ⊕ J) ⊕ (J × Fin 3)) ≃ Labels I J where
  toFun := Sum.elim (Sum.elim (fun i => .inl i) (fun j => .inr (j,0)))
    (fun b => .inr (b.1,b.2.succ))
  invFun := Sum.elim (fun i => .inl (.inl i))
    (fun b => Fin.cases (.inl (.inr b.1)) (fun j => .inr (b.1,j)) b.2)
  left_inv := by
    rintro ((i|j)|⟨j,b⟩)
    · rfl
    · rfl
    · rfl
  right_inv := by
    rintro (i|⟨j,b⟩)
    · rfl
    · cases b using Fin.cases with
      | zero => rfl
      | succ b => rfl

theorem actual_original_cluster_native_moving_uniform_consumer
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
      let Geo (y : Input I J) : Prop :=
        ∀ η : CodimensionOnePoint X,
          0 ≤ ((classIntersectionForm k hdim).baseChange ℝ)
            (originalFiniteTwoStageRealClass p m hCart₁ hCart₂ 1
              (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
      (∀ (M : InvertibleSheaf X),
        (∀ η : CodimensionOnePoint X, ∃ z : Γ(M.obj,⊤),
          (η : X) ∈ M.obj.nonvanishingLocus z) →
        0 ≤ classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) →
        eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) < 0 →
        let Q := (classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) : ℝ)
        let K := -(eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) : ℝ)
        (Module.finrank k Γ(M.obj,⊤) : ℝ) ≤ 1+max (Real.sqrt Q+Q/2) (K/2)) →
      ∀ (C₀ Smax κmin κmax : ℝ), 0 ≤ C₀ → 0 ≤ Smax → 0 < κmin → 0 ≤ κmax →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ (R₀ : ℝ), T ≤ R₀ →
        ∀ (y : Input I J), y ∈ slice (Labels I J) →
        κmin ≤ kappa y → kappa y ≤ κmax → Geo y →
        ∀ (d : ℕ) (u : I ⊕ J → ℤ) (v : J × Fin 3 → ℤ) (L : InvertibleSheaf X),
        LineBundleClass.mk L = C (d : ℤ) u v → (d : ℝ) ≤ R₀+C₀ →
        let S := (d : ℝ) - (∑ i, actualFullProperWeight y i*(u i : ℝ)) -
          ∑ b : J × Fin 3, y (.inr (b.1,b.2.succ))*(v b : ℝ)
        0 ≤ S → S ≤ Smax →
        (Module.finrank k Γ(L.obj,⊤) : ℝ)/R₀ ≤ max S (kappa y/2)+ε := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hData⟩ :=
    actual_original_cluster_native_moving_data p hp o s hs a e hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX C Geo hMoving C₀ Smax κmin κmax hC hS hκmin hκmax ε hε
  let α := (I ⊕ J) ⊕ (J × Fin 3)
  let Ncard : ℝ := Fintype.card α
  obtain ⟨T,hT,hUniform⟩ :=
    BiranII.OriginalMovingUniformEstimate.Literal.literal_original_moving_uniform_estimate
      C₀ Smax Ncard κmin κmax hC hS (by positivity) hκmin hκmax ε hε
  refine ⟨T,hT,?_⟩
  intro R₀ hR y hy hκ hκ' hGeo d u v L hL hdR S hS₀ hSmax
  let H₀ := Module.finrank k Γ(L.obj,⊤)
  by_cases hPositive : 0 < H₀
  · obtain ⟨D,F,dM,uM,vM,hF,hFD,hD,hClass,hNoFixed,hH₀,hTri,hDM,⟨hQ₀,hQread⟩,hLinear,hSread⟩ :=
      hData (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ)))
        hGeo d u v L hL hPositive
    let M : InvertibleSheaf X := EPI.NativeMovingCartierPrimeAvoidance.actualMovingLine (D-F)
    let Q : ℝ := (classIntersectionNumber k X (LineBundleClass.mk M) (LineBundleClass.mk M) : ℝ)
    let K : ℝ := -(eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) : ℝ)
    let xe : α ≃ Labels I J := originalFullLabelEquiv
    let x' (i : α) := y (xe i)
    let m' : α → ℝ := Sum.elim (fun i => (uM i : ℝ)) (fun b => (vM b : ℝ))
    have hx' : (∑ i : α, (x' i)^2) = 1 :=
      (xe.sum_comp (fun i => (y i)^2)).trans hy.1
    have hk' : (∑ i : α, x' i)-3 = kappa y := by
      change (∑ i : α, y (xe i))-3 = (∑ i, y i)-3
      exact congrArg (fun z : ℝ => z-3) (xe.sum_comp y)
    have hSqSum : (∑ i : α, (m' i)^2) =
        (∑ i : I ⊕ J, (uM i : ℝ)^2) + ∑ b : J × Fin 3, (vM b : ℝ)^2 :=
      Fintype.sum_sum_type (fun i : (I ⊕ J) ⊕ (J × Fin 3) => (m' i)^2)
    have hSum : (∑ i : α, m' i) =
        (∑ i : I ⊕ J, (uM i : ℝ)) + ∑ b : J × Fin 3, (vM b : ℝ) :=
      Fintype.sum_sum_type (fun i : (I ⊕ J) ⊕ (J × Fin 3) => m' i)
    have hQread' : Q = (dM : ℝ)^2 - (∑ i : α, (m' i)^2) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hQread
      change Q = _ at h
      push_cast at h
      rw [h,hSqSum]
      simp only [pow_two]
      ring
    have hLinear' : K = (∑ i : α, m' i)-3*(dM : ℝ) := by
      have h := congrArg (fun z : ℤ => -(z : ℝ)) hLinear
      change K = _ at h
      push_cast at h
      rw [h,hSum]
      ring
    have hDot : (∑ i : α, x' i*m' i) =
        (∑ i : I ⊕ J, actualFullProperWeight y i*(uM i : ℝ)) +
          ∑ b : J × Fin 3, y (.inr (b.1,b.2.succ))*(vM b : ℝ) := by
      have hX₁ (i : I ⊕ J) : x' (.inl i) = actualFullProperWeight y i := by
        cases i <;> rfl
      have hX₂ (b : J × Fin 3) : x' (.inr b) = y (.inr (b.1,b.2.succ)) := rfl
      rw [Fintype.sum_sum_type]
      simp only [hX₁,hX₂,m',Sum.elim_inl,Sum.elim_inr]
    have hQnonneg : 0 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast hQ₀
    have hSq' : 0 ≤ (dM : ℝ)^2 - ∑ i : α, (m' i)^2 := by
      rw [← hQread']
      exact hQnonneg
    have hS' : (dM : ℝ) - (∑ i : α, x' i*m' i) ≤ S := by
      have hSRead' : (dM : ℝ) - (∑ i : I ⊕ J, actualFullProperWeight y i*(uM i : ℝ)) -
          ∑ b : J × Fin 3, y (.inr (b.1,b.2.succ))*(vM b : ℝ) ≤ S := hSread.2
      rw [hDot]
      linarith only [hSRead']
    obtain ⟨hQupper,_hDev,hErr⟩ :=
      original_moving_coordinate_concentration x' m' (dM : ℝ) S
        (Nat.cast_nonneg dM) hx' hSq' hS'
    rw [← hQread'] at hQupper
    rw [← hLinear',hk'] at hErr
    have hdM' : (dM : ℝ) ≤ (d : ℝ) := by exact_mod_cast hDM
    have hMbound (hK : 0 < K) :
        (H₀ : ℝ) ≤ 1+max (Real.sqrt Q+Q/2) (K/2) := by
      have hLinearNeg : eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) < 0 := by
        have h : (eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) : ℝ) < 0 := by
          change 0 < -(eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk M)) : ℝ) at hK
          linarith only [hK]
        exact_mod_cast h
      have h := hMoving M hNoFixed hQ₀ hLinearNeg
      change (Module.finrank k Γ(M.obj,⊤) : ℝ) ≤ 1+max (Real.sqrt Q+Q/2) (K/2) at h
      have hH : Module.finrank k Γ(M.obj,⊤) = H₀ := hH₀
      rw [hH] at h
      exact h
    exact hUniform R₀ Q K S (kappa y) dM H₀ hR (hdM'.trans hdR) hTri
      hQnonneg hQupper hS₀ hSmax hκ hκ' hErr hMbound
  · have hZero : H₀ = 0 := Nat.eq_zero_of_not_pos hPositive
    change (H₀ : ℝ)/R₀ ≤ _
    rw [hZero]
    simp only [Nat.cast_zero,zero_div]
    exact add_nonneg (hS₀.trans (le_max_left _ _)) hε.le
end
end BiranII.OriginalClusterNativeMovingUniformConsumer
