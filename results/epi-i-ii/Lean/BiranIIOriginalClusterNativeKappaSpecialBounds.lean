import BiranIIOriginalClusterNativeSpecialDegreeBounds
import BiranIIOriginalKappaPolynomialSpecialBounds
import BiranIIOriginalClusterNativeMovingUniform

/-! On the exact original same marked X and signed line family M of
§11.1, the native full moving-part bound gives the κ-special estimate
without the degree-branch threshold κ≥2/3. All geometry is supplied
by the actual original two-stage moving-member bound and prior native
rows; no additional moving member hypothesis is part of the theorem. -/

namespace BiranII.OriginalClusterNativeKappaSpecialBounds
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
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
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

open BiranII.OriginalClusterNativeDegreeTransitionBound
open BiranII.OriginalClusterSignedDegreeRowReadback
open EPI.Endpoint
open BiranII.OriginalClusterNativeSpecialDegreeBounds
open BiranII.OriginalClusterNativeMovingUniformConsumer
open BiranII.OriginalKappaPolynomialSpecialBounds

theorem actual_original_cluster_native_kappa_special_bounds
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
    {T : Type v} (l : Filter T)
    (xT : T → Input I J) (x : Input I J)
    (hxT : ∀ t, xT t ∈ slice (Labels I J)) (hx : x ∈ slice (Labels I J))
    (hxLim : Tendsto xT l (𝓝 x)) (hκx : 0 < kappa x)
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
          2*(H₀ t d : ℝ)/r t ≤ S t d+kappa (xT t)+ε ∧
          2*(H₁ t d : ℝ)/r t ≤ kappa (xT t)-S t d+kappa (xT t)+ε ∧
          ((2*H₀ t d+L t-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤
            kappa (xT t)/2+kappa (xT t)+ε := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hSpecialAll⟩ :=
    actual_original_cluster_native_special_degree_bounds p hp o s hs a e
      hKeep hOther hCoe hRatio l xT x hxT hx hxLim hκx r hr c A₀ hc hA₀ n nV nH hn hNear
  obtain ⟨_hInt',_hNoeth',_hProj',_hFact',_hdim',_hCart₁',_hCart₂',hEst⟩ :=
    BiranII.OriginalClusterNativeMovingUniform.actual_original_cluster_native_moving_uniform p hp o s hs a e
      hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo u S w H₀ L H₁ hNative
  obtain ⟨M,hRows,hRead,hSpecial⟩ := hSpecialAll hNative
  refine ⟨M,hRows,hRead,?_⟩
  let κlo : ℝ := kappa x/2
  let κhi : ℝ := kappa x+1
  let Smax : ℝ := κhi+1
  have hκlo : 0 < κlo := by unfold κlo; positivity
  have hκhi : 0 ≤ κhi := by unfold κhi; positivity
  have hSmax : 0 ≤ Smax := by unfold Smax; positivity
  have hKLim : Tendsto (fun t => kappa (xT t)) l (𝓝 (kappa x)) := by
    unfold kappa
    exact (tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hxLim i).sub tendsto_const_nhds
  have hLoT : ∀ᶠ t in l, κlo ≤ kappa (xT t) := by
    have h : κlo < kappa x := by unfold κlo; linarith only [hκx]
    exact (hKLim.eventually (lt_mem_nhds h)).mono fun _ ht => ht.le
  have hHiT : ∀ᶠ t in l, kappa (xT t) ≤ κhi := by
    have h : kappa x < κhi := by unfold κhi; linarith
    exact (hKLim.eventually (gt_mem_nhds h)).mono fun _ ht => ht.le
  have hxWithin : Tendsto xT l (𝓝[slice (Labels I J)] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxLim,Filter.Eventually.of_forall hxT⟩
  have hNativeT : ∀ᶠ t in l, Geo (xT t) := hxWithin.eventually hNative
  let Euler (t : T) (d : ℕ) := Scheme.Modules.eulerCharBelow k X (M t d).obj 2
  have hEulerExact (t : T) (d : ℕ) :
      2*Euler t d = 2*((d+2).choose 2 : ℤ) -
        (∑ i : I ⊕ J, ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ) *
          (((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)+1)) -
        ∑ b : J × Fin 3, nH t b*(nH t b+1) := by
    have hRow := hRows t d
    unfold ActualSignedDegreeRow at hRow
    obtain ⟨_hClass,_hFrame,_hSec,_hFin,_hHigher,hχ,_hNeg,_hPos⟩ := hRow
    exact hχ
  have hEulerLength (t : T) (d : ℕ) :
      Euler t d = (BiranII.tri (d+1) : ℤ)-(L t : ℤ) :=
    (hRead t d).2.1
  have hEps (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
        |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t d → 0 < H₁ t d →
        0 ≤ S t d ∧ S t d < kappa (xT t)+ε ∧
        (H₀ t d : ℝ)/r t ≤ max (S t d) (kappa (xT t)/2)+ε := by
    let η : ℝ := min ε 1
    have hη : 0 < η := lt_min hε zero_lt_one
    have hηε : η ≤ ε := min_le_left _ _
    have hη₁ : η ≤ 1 := min_le_right _ _
    obtain ⟨T₀,_hT₀,hUniform⟩ :=
      hEst A₀ Smax κlo κhi hA₀ hSmax hκlo hκhi ε hε
    filter_upwards [hSpecial η hη,hLoT,hHiT,hNativeT,hr.eventually (eventually_ge_atTop T₀)]
      with t ht hLo hHi hGeo hLarge
    refine ⟨ht.1,?_⟩
    intro d hd h₀ h₁
    obtain ⟨hS₀,hS₁,_hOld⟩ := ht.2 d hd h₀ h₁
    let u' (i : I ⊕ J) : ℤ := ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)
    let S' := (d : ℝ) - (∑ i : I ⊕ J, actualFullProperWeight (xT t) i*(u' i : ℝ)) -
      ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ)
    have hEq : S' = S t d := by
      unfold S' S u
      simp only [u',Int.cast_natCast]
      ring
    have hS₀' : 0 ≤ S' := by rw [hEq]; exact hS₀
    have hS₁' : S' ≤ Smax := by
      rw [hEq]
      unfold Smax
      linarith only [hS₁,hHi,hη₁]
    have hdUpper : (d : ℝ) ≤ r t+A₀ := by linarith only [(abs_le.mp hd).2]
    have hClass : LineBundleClass.mk (M t d) =
        originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ) u' (nH t) := by
      have hRow := hRows t d
      unfold ActualSignedDegreeRow at hRow
      exact hRow.1
    have hBnd := hUniform (r t) hLarge (xT t) (hxT t) hLo hHi hGeo
      d u' (nH t) (M t d) hClass hdUpper hS₀' hS₁'
    change (Module.finrank k Γ((M t d).obj,⊤) : ℝ)/r t ≤
      max S' (kappa (xT t)/2)+ε at hBnd
    rw [(hRead t d).1,hEq] at hBnd
    exact ⟨hS₀,hS₁.trans_le (by linarith only [hηε]),hBnd⟩
  exact original_kappa_polynomial_special_bounds p o l xT hxT r hr c A₀ n nV nH hNear
    Euler hEulerExact hEulerLength hEps

end
end BiranII.OriginalClusterNativeKappaSpecialBounds
