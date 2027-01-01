import BiranIIOriginalClusterMovingSignedTransitionEndpoints
import BiranIIOriginalMovingSignedOffsetReadback
import BiranIIOriginalMovingOrderTransitionMajorant
import BiranIIOriginalSignedTransitionEulerBound
import BiranIIOriginalClusterSignedDegreeRowReadback

/-! Actual §11.1 moving-order bound on one literal full original X. The fixed original marked curve may move in the selected first direction, and the actual all-list corrected convexity on this moved roster is used. Choose a single bounded auxiliary integer shift family before all error tolerances; exact native endpoints and signed Euler for neighboring orders give the original h⁰ estimate with its actual variable coefficient v. -/
namespace BiranII.OriginalClusterNativeSpecialMovingHZero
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
universe u w z v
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
open BiranII.OriginalClusterSignedDegreeEndpointFamily
open BiranII.OriginalClusterFullNativeIntersections
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalSignedTransitionAdjointNorm
open EPI.Quartet.Asymptotic
open Filter Topology


open BiranII.OriginalClusterSignedTransitionEndpoints
open BiranII.OriginalSignedTransitionEulerBound
open BiranII.OriginalSignedTransitionAffineMajorant

open BiranII.OriginalClusterSignedDegreeRowReadback
open BiranII.OriginalClusterMovingSignedTransitionEndpoints
open BiranII.OriginalMovingSignedOffsetReadback BiranII.OriginalMovingOrderTransitionMajorant
open EPI.Endpoint
theorem actual_original_cluster_native_special_moving_HZero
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
    (chosen : J × Fin 3)
    (hMoveConv : ∀ (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℕ) (d h : ℕ),
      let _ : DecidableEq J := Classical.decEq J
      let H (b : ℕ) (r : J × Fin 3) := if r=chosen then b else nH r
      let w (b : ℕ) (j : J) : Orders := ⟨nV j,H b (j,0),H b (j,1),H b (j,2)⟩
      let F (b : ℕ) := EPI.Endpoint.dimensions p n o (w b) (d+1)
      2*F (h+1) ≤ F h+F (h+2)+1)
    {T : Type v} (l : Filter T)
    (xT : T → Input I J) (x : Input I J)
    (hxT : ∀ t, xT t ∈ slice (Labels I J)) (hx : x ∈ slice (Labels I J))
    (hxLim : Tendsto xT l (𝓝 x)) (hκx : 0 < kappa x)
    (hvx : 0 < x (.inr (chosen.1,chosen.2.succ)))
    (r : T → ℝ) (hr : Tendsto r l atTop)
    (c A₀ : ℝ) (hc : 0 ≤ c) (hA₀ : 0 ≤ A₀)
    (n : T → I → ℕ) (nV : T → J → ℕ) (nH : T → J × Fin 3 → ℤ)
    (hn : ∀ t b, -1 ≤ nH t b)
    (hNear : ∀ t i, |(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ) -
      r t * xT t i| ≤ c)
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
      let Geo (y : Input I J) : Prop :=
        NativeRetainedRealNef k hdim
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂ 1
            (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
      let u (t : T) : ℝ :=
        (∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
          ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) +
        ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ)
      let S (t : T) (d : ℕ) := (d : ℝ)-u t
      let w (t : T) (j : J) : Orders :=
        ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
      let H₀ (t : T) (d : ℕ) := EPI.Endpoint.dimensions p (n t) o (w t) (d+1)
      let L (t : T) := BiranII.jetLength (Criteria.vector (n t) (w t))
      let H₁ (t : T) (d : ℕ) := H₀ t d+L t-BiranII.tri (d+1)
      (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo y) →
      ∃ M : T → ℕ → InvertibleSheaf X,
        (∀ t (d : ℕ), ActualSignedDegreeRow p o (n t) (nV t) (nH t) hdim
          (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ)
            (fun i => ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)) (nH t))
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) d (M t d)) ∧
        (∀ t (d : ℕ),
          Module.finrank k Γ((M t d).obj,⊤) = H₀ t d ∧
          Scheme.Modules.eulerCharBelow k X (M t d).obj 2 =
            (BiranII.tri (d+1) : ℤ)-(L t : ℤ) ∧
          Module.finrank k (Cohomology (M t d).obj 1) = H₁ t d) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
          |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t d → 0 < H₁ t d →
          0 ≤ S t d ∧ S t d < kappa (xT t)+ε ∧
          2*(H₀ t d : ℝ)/r t ≤ S t d+xT t (.inr (chosen.1,chosen.2.succ))+ε := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let label : Labels I J := .inr (chosen.1,chosen.2.succ)
  let v₀ := x label
  let vT (t : T) := xT t label
  have hv₀ : 0 < v₀ := hvx
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(kappa x+v₀+4)/v₀)
  have hKReal : kappa x+v₀+4 < (K:ℝ)*(v₀/2) := by
    have hh := (div_lt_iff₀ hv₀).mp hK
    nlinarith only [hh]
  let nH' (δ : Fin (2*K+1)) (t : T) := actualOriginalSignedNearOrderShift chosen (actualOriginalMovingOffset K δ) (nH t)
  let δ₀ : Fin (2*K+1) := ⟨K,by omega⟩
  have hShift₀ (t : T) :
      actualOriginalSignedNearOrderShift chosen (actualOriginalMovingOffset K δ₀) (nH t) = nH t := by
    change nH' δ₀ t = nH t
    funext b
    simp [nH',actualOriginalSignedNearOrderShift,actualOriginalMovingOffset,δ₀]
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hBound⟩ :=
    actual_original_cluster_moving_signed_transition_endpoints p hp o s hs a e hKeep hOther hCoe hRatio
      l xT x hxT hx hxLim r hr c hc n nV nH hn hNear chosen K
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo u S w H₀ L H₁ hNative
  obtain ⟨M,hRows,hEnds⟩ := hBound hNative
  let M₀ (t : T) (d : ℕ) := M δ₀ t d
  have hBaseRows (t : T) (d : ℕ) :
      ActualSignedDegreeRow p o (n t) (nV t) (nH t) hdim
        (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ)
          (fun i => ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)) (nH t))
        (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) d (M₀ t d) := by
    simpa only [hShift₀ t] using hRows δ₀ t d
  have hRead (t : T) (d : ℕ) :
      Module.finrank k Γ((M₀ t d).obj,⊤) = H₀ t d ∧
      Scheme.Modules.eulerCharBelow k X (M₀ t d).obj 2 =
        (BiranII.tri (d+1) : ℤ)-(L t : ℤ) ∧
      Module.finrank k (Cohomology (M₀ t d).obj 1) = H₁ t d :=
    actual_signed_degree_row_polynomial_readback p o (n t) (nV t) (nH t) (hn t)
      hdim _ _ d (M₀ t d) (hBaseRows t d)
  refine ⟨M₀,hBaseRows,hRead,?_⟩
  intro ε hε
  let η := min (ε/2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hηε : η ≤ ε/2 := min_le_left _ _
  have hη₁ : η ≤ 1 := min_le_right _ _
  let N : ℝ := Fintype.card (Labels I J)
  let B := A₀^2+N*(c+(K:ℝ))^2+3*A₀+2+N*(c+(K:ℝ))
  have hBN : 0 ≤ B := by dsimp [B,N]; positivity
  have hTK : Tendsto (fun t => kappa (xT t)) l (𝓝 (kappa x)) := by
    have hC : Continuous (fun y : Input I J => kappa y) := by unfold kappa; fun_prop
    exact hC.continuousAt.tendsto.comp hxLim
  have hTV : Tendsto vT l (𝓝 v₀) := tendsto_pi_nhds.mp hxLim label
  have hKL : ∀ᶠ t in l, 0 < kappa (xT t) := hTK.eventually (lt_mem_nhds hκx)
  have hKU : ∀ᶠ t in l, kappa (xT t) < kappa x+1 :=
    hTK.eventually (gt_mem_nhds (by linarith))
  have hVL : ∀ᶠ t in l, v₀/2 < vT t := hTV.eventually (lt_mem_nhds (by linarith only [hv₀]))
  have hVU : ∀ᶠ t in l, vT t < v₀+1 := hTV.eventually (gt_mem_nhds (by linarith))
  have hRPos : ∀ᶠ t in l, 0 < r t := hr.eventually (eventually_gt_atTop 0)
  have hRBig : ∀ᶠ t in l, (B+(K:ℝ)^2)/(ε/2) < r t :=
    hr.eventually (eventually_gt_atTop _)
  have hMlarge : ∀ᶠ t in l, 2*((K:ℝ)+c+1)/v₀ < r t :=
    hr.eventually (eventually_gt_atTop _)
  have hF := hEnds η hη
  filter_upwards [hF,hKL,hKU,hVL,hVU,hRPos,hRBig,hMlarge] with t hFt hKLt hKUt hVLt hVUt hRt hRBigT hMlargeT
  have hvT : 0 < vT t := by linarith only [hv₀,hVLt]
  have hCBound : kappa (xT t)+2*η+vT t ≤ (K:ℝ)*vT t := by
    have hh := mul_le_mul_of_nonneg_left hVLt.le (Nat.cast_nonneg K)
    nlinarith only [hKReal,hh,hKUt,hVUt,hη₁]
  have hErr : (B+(K:ℝ)^2)/r t ≤ ε/2 := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hRBigT
    exact (div_le_iff₀ hRt).mpr (by nlinarith only [hh])
  have hmReal : (K:ℝ) ≤ (nH t chosen:ℝ) := by
    have hL := (div_lt_iff₀ hv₀).mp hMlargeT
    have hMul := mul_le_mul_of_nonneg_left hVLt.le hRt.le
    have hNearPt := (abs_le.mp (hNear t label)).1
    change -c ≤ (nH t chosen:ℝ)-r t*vT t at hNearPt
    nlinarith only [hL,hMul,hNearPt]
  have hmZ : (K:ℤ) ≤ nH t chosen := by exact_mod_cast hmReal
  let m₀ := (nH t chosen).toNat
  have hmCast : (m₀:ℤ)=nH t chosen :=
    Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg K) hmZ)
  have hmK : K ≤ m₀ := by
    rw [← hmCast] at hmZ
    exact_mod_cast hmZ
  refine ⟨hRt,?_⟩
  intro d hd h₀ h₁
  have hH := hRead t d
  have hE₀ := hFt δ₀ d
  rw [hShift₀ t] at hE₀
  have hSBase : (d:ℝ) -
    (∑ i : I ⊕ J, actualFullProperWeight (xT t) i*((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i:ℝ)) -
    (∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH t z:ℝ)) = S t d := by
    dsimp [S,u]
    ring
  have hS₀ : 0 ≤ S t d := by
    by_contra! hbad
    have hZ := (hE₀.1 (by rw [hSBase]; exact hbad)).2
    change Module.finrank k Γ((M₀ t d).obj,⊤)=0 at hZ
    rw [hH.1] at hZ
    omega
  have hS₁ : S t d < kappa (xT t)+η := by
    by_contra! hbad
    have hP := (hE₀.2 (by rw [hSBase]; exact hbad)).2.1
    change Module.finrank k Γ((M₀ t d).obj,⊤)+L t=BiranII.tri (d+1) at hP
    rw [hH.1] at hP
    change 0 < H₀ t d+L t-BiranII.tri (d+1) at h₁
    omega
  let lo := m₀-⌈(kappa (xT t)+η-S t d)/vT t⌉₊
  let hi := m₀+⌊(S t d+η)/vT t⌋₊+1
  have hCeilK : ⌈(kappa (xT t)+η-S t d)/vT t⌉₊ ≤ K := by
    have hCeil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hS₁.le) hvT.le)
    have hh := mul_lt_mul_of_pos_right hCeil hvT
    rw [add_mul,div_mul_cancel₀ _ hvT.ne',one_mul] at hh
    have h : (⌈(kappa (xT t)+η-S t d)/vT t⌉₊:ℝ) ≤ (K:ℝ) := by
      apply le_of_mul_le_mul_right _ hvT
      linarith only [hh,hS₀,hCBound,hη]
    exact_mod_cast h
  obtain ⟨hLM,hMH,⟨hLoL,hLoU⟩,⟨hHiL,hHiU⟩,hLoRad,hHiRad⟩ :=
    original_moving_order_transition_endpoints (S t d) (kappa (xT t)) η (vT t) (K:ℝ)
      m₀ hvT hη hKLt.le hS₀ hS₁.le hCBound (hCeilK.trans hmK)
  obtain ⟨δL,_hOffL,hShiftL,hSumL⟩ :=
    actual_original_moving_signed_offset_readback (nH t) chosen m₀ lo K hmCast hLoRad
  obtain ⟨δH,_hOffH,hShiftH,hSumH⟩ :=
    actual_original_moving_signed_offset_readback (nH t) chosen m₀ hi K hmCast hHiRad
  let H (b : ℕ) (z : J × Fin 3) := if z=chosen then b else (nH t z).toNat
  let w' (b : ℕ) (j : J) : Orders := ⟨nV t j,H b (j,0),H b (j,1),H b (j,2)⟩
  let g (b : ℕ) := dimensions p (n t) o (w' b) (d+1)
  have hConvG (b : ℕ) : 2*g (b+1) ≤ g b+g (b+2)+1 :=
    hMoveConv (n t) (nV t) (fun z => (nH t z).toNat) d b
  have hmEq (b : J × Fin 3) : H m₀ b = (nH t b).toNat := by
    by_cases hb : b=chosen
    · subst b
      exact ite_eq_left rfl
    · exact ite_eq_right hb
  have hGbase : g m₀=H₀ t d := by
    have hw : w' m₀=w t := by
      funext j
      change (⟨nV t j,H m₀ (j,0),H m₀ (j,1),H m₀ (j,2)⟩ : Orders) = w t j
      rw [hmEq,hmEq,hmEq]
    change dimensions p (n t) o (w' m₀) (d+1)=_
    rw [hw]
  have hRankAt (b : ℕ) (δ : Fin (2*K+1))
      (hShift : ∀ z, nH' δ t z = if z=chosen then (b:ℤ) else nH t z) :
      Module.finrank k Γ((M δ t d).obj,⊤)=g b := by
    have hNat (z : J × Fin 3) : (nH' δ t z).toNat=H b z := by
      rw [hShift z]
      by_cases hz : z=chosen <;> simp [H,hz]
    have hLin := (hRows δ t d).2.2.1
    have hOrder : (fun j : J => (⟨nV t j,(nH' δ t (j,0)).toNat,
        (nH' δ t (j,1)).toNat,(nH' δ t (j,2)).toNat⟩ : Orders)) = w' b := by
      funext j
      change (⟨nV t j,(nH' δ t (j,0)).toNat,(nH' δ t (j,1)).toNat,
        (nH' δ t (j,2)).toNat⟩ : Orders) = ⟨nV t j,H b (j,0),H b (j,1),H b (j,2)⟩
      rw [hNat,hNat,hNat]
    have hE : Nonempty (Γ((M δ t d).obj,⊤) ≃ₗ[k] planeSystem p (n t) o d (w' b)) := by
      rw [← hOrder]
      exact hLin
    obtain ⟨E⟩ := hE
    exact E.finrank_eq
  let sδ (δ : Fin (2*K+1)) : ℝ := (d:ℝ) -
    (∑ i : I ⊕ J, actualFullProperWeight (xT t) i*((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i:ℝ)) -
    ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH' δ t b:ℝ)
  have hSAt (b : ℕ) (δ : Fin (2*K+1))
      (hSum : ∀ x : J × Fin 3 → ℝ,
        (∑ z, x z*(nH' δ t z:ℝ)) = (∑ z, x z*(nH t z:ℝ)) + x chosen*((b:ℝ)-(m₀:ℝ))) :
      sδ δ = S t d+vT t*((m₀:ℝ)-(b:ℝ)) := by
    change (d:ℝ) -
      (∑ i : I ⊕ J, actualFullProperWeight (xT t) i*((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i:ℝ)) -
      (∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH' δ t z:ℝ)) = _
    rw [hSum (fun z => xT t (.inr (z.1,z.2.succ)))]
    dsimp [S,u,vT,label]
    ring
  have hSLo := hSAt lo δL hSumL
  have hSHi := hSAt hi δH hSumH
  have hNeg := (hFt δH d).1 (by
    change sδ δH < 0
    rw [hSHi]
    linarith only [hHiU,hη])
  have hZero : g hi=0 := (hRankAt hi δH hShiftH).symm.trans hNeg.2
  have hPos := (hFt δL d).2 (by
    change kappa (xT t)+η ≤ sδ δL
    rw [hSLo]
    exact hLoL)
  let χ := Scheme.Modules.eulerCharBelow k X (M δL t d).obj 2
  have hGχ : (g lo:ℤ)=χ := by
    have hEq := hPos.2.2
    change χ = (Module.finrank k Γ((M δL t d).obj,⊤):ℤ) at hEq
    rw [hRankAt lo δL hShiftL] at hEq
    exact hEq.symm
  have hχ := (hRows δL t d).2.2.2.2.2.1
  have hEuler := actual_original_signed_transition_euler_error
    (n t) (nV t) (nH' δL t) (xT t) (r t) A₀ (c+(K:ℝ)) d χ
      (hxT t).1 hχ hd
      (actual_original_moving_signed_shift_perturbation (n t) (nV t) (nH t) chosen K δL
        (xT t) (r t) c (hNear t))
  change |2*(χ:ℝ)-2*r t*((d:ℝ)-
      (∑ i : Labels I J, xT t i*(actualSignedRetainedOrders (n t) (nV t) (nH' δL t) i:ℝ))-
      kappa (xT t)/2)|≤B at hEuler
  rw [actual_original_signed_pair_readback] at hEuler
  have hSP : (d:ℝ) -
      ((∑ i : I ⊕ J, actualFullProperWeight (xT t) i*((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i:ℝ)) +
        ∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH' δL t z:ℝ)) = sδ δL := by
    dsimp [sδ]
    ring
  change |2*(χ:ℝ)-2*r t*((d:ℝ)-
      ((∑ i : I ⊕ J, actualFullProperWeight (xT t) i*((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i:ℝ)) +
        ∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH' δL t z:ℝ))-kappa (xT t)/2)|≤B at hEuler
  rw [hSP,hSLo] at hEuler
  have hEU := (abs_le.mp hEuler).2
  have hEulerU : 2*(χ:ℝ) ≤ 2*r t*(S t d+vT t*((m₀:ℝ)-(lo:ℝ))-kappa (xT t)/2)+B := by
    linarith only [hEU]
  have hBound := original_moving_order_corrected_affine_majorant g (fun _ => χ)
    m₀ lo hi (S t d) (kappa (xT t)) η (vT t) (r t) B K hRt hBN
      (Nat.cast_nonneg _) hLM hMH hConvG hLoRad hHiRad hLoU.le hHiL hZero hGχ hEulerU
  rw [hGbase] at hBound
  exact ⟨hS₀,hS₁.trans_le (by linarith only [hηε,hε]),
    by linarith only [hBound,hErr,hηε]⟩

end
end BiranII.OriginalClusterNativeSpecialMovingHZero
