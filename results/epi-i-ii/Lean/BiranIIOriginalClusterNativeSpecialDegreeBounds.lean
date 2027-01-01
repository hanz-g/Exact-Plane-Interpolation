import BiranIIOriginalClusterNativeDegreeTransitionBound
import BiranIIOriginalClusterSignedDegreeRowReadback

/-! Actual same-line special range and H⁰/H¹/defect estimates for the
degree-motion branch of §11.3. No new geometric assumption; all
bounds are extracted from verified same-M (11.4), exact endpoints
and original signed Euler. The full original marked surface is
unchanged and M is fixed before every error. -/
namespace BiranII.OriginalClusterNativeSpecialDegreeBounds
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

open BiranII.OriginalClusterNativeDegreeTransitionBound
open BiranII.OriginalClusterSignedDegreeRowReadback
open EPI.Endpoint
theorem actual_original_cluster_native_special_degree_bounds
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
          2*(H₀ t d : ℝ)/r t ≤ S t d+1+ε ∧
          2*(H₁ t d : ℝ)/r t ≤ kappa (xT t)-S t d+1+ε ∧
          ((2*H₀ t d+L t-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤
            kappa (xT t)/2+1+ε := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hBound⟩ :=
    actual_original_cluster_native_degree_transition_bound p hp o s hs a e
      hKeep hOther hCoe hRatio l xT x hxT hx hxLim hκx r hr c A₀ hc hA₀ n nV nH hn hNear
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo u S w H₀ L H₁ hNative
  obtain ⟨M,hRows,_hConv,hFinite,hEps⟩ := hBound hNative
  have hRead (t : T) (d : ℕ) :
      Module.finrank k Γ((M t d).obj,⊤) = H₀ t d ∧
      Scheme.Modules.eulerCharBelow k X (M t d).obj 2 =
        (BiranII.tri (d+1) : ℤ)-(L t : ℤ) ∧
      Module.finrank k (Cohomology (M t d).obj 1) = H₁ t d :=
    actual_signed_degree_row_polynomial_readback p o (n t) (nV t) (nH t) (hn t)
      hdim _ _ d (M t d) (hRows t d)
  refine ⟨M,hRows,hRead,?_⟩
  intro ε hε
  let η : ℝ := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hηε : η ≤ ε := min_le_left _ _
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hδ : 0 < ε/4 := by positivity
  let N : ℝ := Fintype.card (Labels I J)
  let B := A₀^2+N*c^2+3*A₀+2+N*c
  have hF := hFinite η hη
  have hG := hEps (ε/4) hδ
  have hLarge : ∀ᶠ t in l, B/(ε/2) < r t := hr.eventually (eventually_gt_atTop _)
  filter_upwards [hF,hG,hLarge] with t hFt hGt hRtB
  have hRt : 0 < r t := hGt.1
  have hErr : B/r t ≤ ε/2 := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hRtB
    apply (div_le_iff₀ hRt).mpr
    linarith only [hh]
  refine ⟨hRt,?_⟩
  intro d hd h₀ h₁
  have hH := hRead t d
  have hS₀ : 0 ≤ S t d := by
    by_contra! hbad
    have hZ := ((hFt.2 d).1 hbad).2
    rw [hH.1] at hZ
    omega
  have hS₁ : S t d < kappa (xT t)+η := by
    by_contra! hbad
    have hRank := ((hFt.2 d).2.1 hbad).2.1
    rw [hH.1] at hRank
    change H₀ t d+L t = BiranII.tri (d+1) at hRank
    change H₀ t d+L t-BiranII.tri (d+1) > 0 at h₁
    omega
  have hB₀ := hGt.2 d hd
  rw [hH.1] at hB₀
  change (H₀ t d : ℝ)/r t ≤
    max 0 (max (S t d-kappa (xT t)/2) ((S t d+1)/2))+ε/4 at hB₀
  have hMax : max 0 (max (S t d-kappa (xT t)/2) ((S t d+1)/2)) ≤
      (S t d+1)/2 := by
    apply max_le
    · linarith only [hS₀]
    · apply max_le
      · linarith only [hS₁,hη₁]
      · exact le_rfl
  have h0Bound : 2*(H₀ t d : ℝ)/r t ≤ S t d+1+ε/2 := by
    rw [mul_div_assoc]
    linarith only [hB₀,hMax]
  let χ := Scheme.Modules.eulerCharBelow k X (M t d).obj 2
  have hRow := hRows t d
  unfold ActualSignedDegreeRow at hRow
  obtain ⟨_hClass,_hFrame,_hSec,_hFin,_hHigher,hχ,_hNeg,_hPos⟩ := hRow
  have hE := actual_original_signed_transition_euler_error
    (n t) (nV t) (nH t) (xT t) (r t) A₀ c d χ (hxT t).1 hχ hd (hNear t)
  change |2*(χ : ℝ)-2*r t*((d : ℝ)-
    (∑ i, xT t i*(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ))-
      kappa (xT t)/2)| ≤ B at hE
  rw [actual_original_signed_pair_readback] at hE
  change |2*(χ : ℝ)-2*r t*(S t d-kappa (xT t)/2)| ≤ B at hE
  have hEL := (abs_le.mp hE).1
  have hLower : 2*r t*(S t d-kappa (xT t)/2)-B ≤ 2*(χ : ℝ) := by
    linarith only [hEL]
  have hDiv := div_le_div_of_nonneg_right hLower hRt.le
  have hMul : 2*r t*(S t d-kappa (xT t)/2)-B =
      r t*(2*S t d-kappa (xT t))-B := by ring
  rw [hMul,sub_div,mul_div_cancel_left₀ _ hRt.ne'] at hDiv
  have hχR : (χ : ℝ) = (BiranII.tri (d+1) : ℝ)-(L t : ℝ) := by
    exact_mod_cast hH.2.1
  have hTri : BiranII.tri (d+1) ≤ H₀ t d+L t := by
    change 0 < H₀ t d+L t-BiranII.tri (d+1) at h₁
    omega
  have h1R : (H₁ t d : ℝ) = (H₀ t d : ℝ)+(L t : ℝ)-(BiranII.tri (d+1) : ℝ) := by
    change ((H₀ t d+L t-BiranII.tri (d+1) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hTri,Nat.cast_add]
  have hRel : 2*(H₁ t d : ℝ)/r t = 2*(H₀ t d : ℝ)/r t-2*(χ : ℝ)/r t := by
    rw [h1R,hχR]
    ring
  have h1Bound : 2*(H₁ t d : ℝ)/r t ≤ kappa (xT t)-S t d+1+ε := by
    rw [hRel]
    linarith only [h0Bound,hDiv,hErr]
  refine ⟨hS₀,hS₁.trans_le (by linarith only [hηε]),by linarith only [h0Bound,hε],
    h1Bound,?_⟩
  have hΔ : 2*H₀ t d+L t-BiranII.tri (d+1) = H₀ t d+H₁ t d := by
    change _ = H₀ t d+(H₀ t d+L t-BiranII.tri (d+1))
    omega
  rw [hΔ,Nat.cast_add,add_div]
  rw [mul_div_assoc] at h0Bound h1Bound
  linarith only [h0Bound,h1Bound,hε]

end
end BiranII.OriginalClusterNativeSpecialDegreeBounds
