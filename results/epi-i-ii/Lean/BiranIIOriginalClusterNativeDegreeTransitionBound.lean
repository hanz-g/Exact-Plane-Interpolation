import BiranIIOriginalClusterSignedTransitionEndpoints
import BiranIIOriginalSignedTransitionEulerBound
import BiranIIOriginalSignedTransitionAffineMajorant

/-! The actual retained §11.1 v=1 estimate (11.4) along an arbitrary
convergent family of directions in the unit slice on the same
literal original full marked surface. One actual family M(t,d) is
chosen before every margin eta and every error epsilon. All the exact
negative/positive endpoints and degree midpoint are retained.
The displayed finite error is uniform in t and in bounded degree
shifts, and yields the actual epsilon form of o(1). -/
namespace BiranII.OriginalClusterNativeDegreeTransitionBound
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

theorem actual_original_cluster_native_degree_transition_bound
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
      let N : ℝ := Fintype.card (Labels I J)
      let U := N*c
      let FiniteBound (M : T → ℕ → InvertibleSheaf X) (η : ℝ) : Prop :=
        let A := A₀+U+N+η+1
        let B := A^2+N*c^2+3*A+2+U
        ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
          let w (j : J) : Orders :=
            ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
          (S t d < 0 → Subsingleton Γ((M t d).obj,⊤) ∧
            Module.finrank k Γ((M t d).obj,⊤) = 0) ∧
          (kappa (xT t) + η ≤ S t d →
            (∀ j : ℕ, Subsingleton (Cohomology (M t d).obj (j+1))) ∧
            Module.finrank k Γ((M t d).obj,⊤) +
                BiranII.jetLength (Criteria.vector (n t) w) = BiranII.tri (d+1) ∧
            Scheme.Modules.eulerCharBelow k X (M t d).obj 2 =
                (Module.finrank k Γ((M t d).obj,⊤) : ℤ)) ∧
          (|(d : ℝ)-r t| ≤ A₀ →
            (Module.finrank k Γ((M t d).obj,⊤) : ℝ)/r t ≤
              max 0 (max (S t d-kappa (xT t)/2) ((S t d+1)/2)) + η/2+B/(2*r t))
      (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo y) →
      ∃ M : T → ℕ → InvertibleSheaf X,
        (∀ t (d : ℕ), ActualSignedDegreeRow p o (n t) (nV t) (nH t) hdim
          (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ)
            (fun i => ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)) (nH t))
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) d (M t d)) ∧
        (∀ t d, 2 * Module.finrank k Γ((M t (d+1)).obj,⊤) ≤
          Module.finrank k Γ((M t d).obj,⊤) + Module.finrank k Γ((M t (d+2)).obj,⊤)) ∧
        (∀ η : ℝ, 0 < η → FiniteBound M η) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
          |(d : ℝ)-r t| ≤ A₀ →
          (Module.finrank k Γ((M t d).obj,⊤) : ℝ)/r t ≤
            max 0 (max (S t d-kappa (xT t)/2) ((S t d+1)/2)) + ε := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hEndpoint⟩ :=
    actual_original_cluster_native_signed_transition_endpoints p hp o s hs a e
      hKeep hOther hCoe hRatio l xT x hxT hx hxLim r hr c hc n nV nH hn hNear
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo u S N U FiniteBound hNative
  obtain ⟨M,hRows,hConv,hEndsAll⟩ := hEndpoint hNative
  have hS (t : T) (d : ℕ) : S t d =
      (d : ℝ) -
      (∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
        ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) -
      ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ) := by
    unfold S u
    ring
  have hI (t : T) : |u t-r t| ≤ U ∧ kappa (xT t) ≤ N := by
    have h := actual_original_signed_transition_input_bound (n t) (nV t) (nH t)
      (xT t) (r t) c hc (hxT t) (hNear t)
    change |(∑ i, xT t i*(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ))-r t|
      ≤ U ∧ kappa (xT t) ≤ N at h
    rw [actual_original_signed_pair_readback] at h
    exact h
  have hKLim : Tendsto (fun t => kappa (xT t)) l (𝓝 (kappa x)) := by
    unfold kappa
    exact (tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hxLim i).sub tendsto_const_nhds
  have hKpos : ∀ᶠ t in l, 0 < kappa (xT t) := hKLim.eventually (lt_mem_nhds hκx)
  have hN₀ : 0 ≤ N := by positivity
  have hU₀ : 0 ≤ U := mul_nonneg hN₀ hc
  have hFinite (η : ℝ) (hη : 0 < η) : FiniteBound M η := by
    unfold FiniteBound
    intro A B
    have hEnds := hEndsAll η hη
    have hUpos : ∀ᶠ t in l, η < u t := by
      filter_upwards [hr.eventually (eventually_gt_atTop (η+U))] with t hRt
      linarith only [hRt,(abs_le.mp (hI t).1).1]
    have hA₁ : A₀ ≤ A := by
      change A₀ ≤ A₀+U+N+η+1
      linarith only [hU₀,hN₀,hη]
    have hA₂ : 0 ≤ A := hA₀.trans hA₁
    have hB₀ : 0 ≤ B := by positivity
    filter_upwards [hEnds,hKpos,hUpos,hr.eventually (eventually_gt_atTop 0)] with t hEnd hκ hu hRt
    refine ⟨hRt,?_⟩
    intro d w
    refine ⟨?_,?_,?_⟩
    · intro hz
      rw [hS t d] at hz
      exact (hEnd d).1 hz
    · intro hz
      rw [hS t d] at hz
      exact (hEnd d).2 hz
    · intro hDegree
      let g (j : ℕ) := Module.finrank k Γ((M t j).obj,⊤)
      let χ (j : ℕ) := Scheme.Modules.eulerCharBelow k X (M t j).obj 2
      have hNeg (j : ℕ) (hj : (j : ℝ)-u t < 0) : g j = 0 := by
        change S t j < 0 at hj
        rw [hS t j] at hj
        exact ((hEnd j).1 hj).2
      have hPos (j : ℕ) (hj : kappa (xT t)+η ≤ (j : ℝ)-u t) :
          (g j : ℤ) = χ j := by
        change kappa (xT t)+η ≤ S t j at hj
        rw [hS t j] at hj
        exact ((hEnd j).2 hj).2.2.symm
      have hEuler (j : ℕ) (hj : |(j : ℝ)-r t| ≤ A) :
          |2*(χ j : ℝ)-2*r t*((j : ℝ)-u t-kappa (xT t)/2)| ≤ B := by
        have hRow := hRows t j
        unfold ActualSignedDegreeRow at hRow
        obtain ⟨_hClass,_hFrame,_hSec,_hFin,_hHigher,hχ,_hNeg,_hPos⟩ := hRow
        have h := actual_original_signed_transition_euler_error
          (n t) (nV t) (nH t) (xT t) (r t) A c j (χ j) (hxT t).1 hχ hj (hNear t)
        change |2*(χ j : ℝ)-2*r t*((j : ℝ)-
          (∑ i, xT t i*(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ))-
            kappa (xT t)/2)| ≤ B at h
        rw [actual_original_signed_pair_readback] at h
        exact h
      have hKA : U+kappa (xT t)+η+1 ≤ A := by
        change U+kappa (xT t)+η+1 ≤ A₀+U+N+η+1
        linarith only [(hI t).2,hA₀]
      exact original_degree_transition_affine_majorant g χ (u t) (kappa (xT t)) η (r t)
        U A B d hRt hη hκ.le hu (hI t).1 hKA hB₀ (hDegree.trans hA₁)
        (hConv t) hNeg hPos hEuler
  refine ⟨M,hRows,hConv,hFinite,?_⟩
  intro ε hε
  let A := A₀+U+N+ε+1
  let B := A^2+N*c^2+3*A+2+U
  have hF := hFinite ε hε
  unfold FiniteBound at hF
  have hLarge : ∀ᶠ t in l, B/ε < r t := hr.eventually (eventually_gt_atTop _)
  filter_upwards [hF,hLarge] with t hData hRLarge
  refine ⟨hData.1,?_⟩
  intro d hd
  have hBound := (hData.2 d).2.2 hd
  have hErr : B/(2*r t) ≤ ε/2 := by
    have hBlt := (div_lt_iff₀ hε).mp hRLarge
    have hRt : 0 < 2*r t := mul_pos (by norm_num) hData.1
    apply (div_le_iff₀ hRt).mpr
    nlinarith only [hBlt]
  change (Module.finrank k Γ((M t d).obj,⊤) : ℝ)/r t ≤
    max 0 (max (S t d-kappa (xT t)/2) ((S t d+1)/2)) + ε/2+B/(2*r t) at hBound
  linarith only [hBound,hErr]

end
end BiranII.OriginalClusterNativeDegreeTransitionBound
