import BiranIIOriginalClusterFullNativeIntersections
import BiranIIOriginalSignedTransitionAdjointNorm

/-! Actual retained Paper II §11.1 negative and positive transition
endpoints, including a varying sequence of directions converging on the
same original full marked surface. The actual native family M(t,d) is
fixed on one literal X for every signed list and every degree.
The normalized shifted clipped vectors are tested in the actual real
nef neighborhood. No new numerical nef assumption is introduced. -/
namespace BiranII.OriginalClusterSignedTransitionEndpoints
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

theorem actual_original_cluster_native_signed_transition_endpoints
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
    (hxLim : Tendsto xT l (𝓝 x))
    (r : T → ℝ) (hr : Tendsto r l atTop)
    (c : ℝ) (hc : 0 ≤ c)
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
      (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo y) →
      ∃ M : T → ℕ → InvertibleSheaf X,
        (∀ t (d : ℕ), ActualSignedDegreeRow p o (n t) (nV t) (nH t) hdim
          (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ)
            (fun i => ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)) (nH t))
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) d (M t d)) ∧
        (∀ t d, 2 * Module.finrank k Γ((M t (d+1)).obj,⊤) ≤
          Module.finrank k Γ((M t d).obj,⊤) + Module.finrank k Γ((M t (d+2)).obj,⊤)) ∧
        ∀ (η : ℝ), 0 < η → ∀ᶠ t in l, ∀ d : ℕ,
          let w (j : J) : Orders :=
            ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
          let s : ℝ := (d : ℝ) -
            (∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
              ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) -
            ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ)
          (s < 0 → Subsingleton Γ((M t d).obj,⊤) ∧
            Module.finrank k Γ((M t d).obj,⊤) = 0) ∧
          (kappa (xT t) + η ≤ s →
            (∀ j : ℕ, Subsingleton (Cohomology (M t d).obj (j+1))) ∧
            Module.finrank k Γ((M t d).obj,⊤) +
                BiranII.jetLength (Criteria.vector (n t) w) = BiranII.tri (d+1) ∧
            Scheme.Modules.eulerCharBelow k X (M t d).obj 2 =
                (Module.finrank k Γ((M t d).obj,⊤) : ℤ)) := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hFam⟩ :=
    actual_original_cluster_signed_degree_endpoint_family p hp o s hs a e
      hKeep hOther hCoe hRatio
  obtain ⟨_hInt',_hNoeth',_hProj',_hFact',_hdim',_hCart₁',_hCart₂',hInter⟩ :=
    actual_original_cluster_full_native_intersections p hp o s hs a e
      hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  choose M hRows hConv using (fun t : T => hFam (n t) (nV t) (nH t) (hn t))
  refine ⟨M,hRows,hConv,?_⟩
  let w (t : T) (j : J) : Orders :=
    ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
  let z (t : T) := Criteria.vector (Criteria.above (n t)) (Criteria.shiftMarks (w t) (fun _ => true))
  let B : ℝ := (Fintype.card (Labels I J) : ℝ)*((c+2)^2+2*c)
  have hNeighborhood : Neighborhood p o x := by
    unfold Neighborhood
    filter_upwards [hNative,self_mem_nhdsWithin] with y hN hy
    exact hInter y hy hN
  have hxWithin : Tendsto xT l (𝓝[slice (Labels I J)] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxLim,Filter.Eventually.of_forall hxT⟩
  have hNativeT : ∀ᶠ t in l, Geo (xT t) := hxWithin.eventually hNative
  have hClose : ∀ᶠ t in l, ∀ i, |(z t i : ℝ)-r t*xT t i| ≤ c+2 := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with t ht
    exact (actual_original_signed_shifted_adjoint_estimate
      (n t) (nV t) (nH t) (xT t) (r t) c 0 ht.le hc (hxT t) (hn t) (hNear t)).1
  have hScale : Tendsto (fun t => ray (r t) (z t)) l (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply EPI.Quartet.Asymptotic.bounded_change hr (tendsto_pi_nhds.mp hxLim i) (c+2)
    filter_upwards [hClose,hr.eventually (eventually_gt_atTop 0)] with t ht hR
    change |(z t i : ℝ)/r t - xT t i| ≤ (c+2)/r t
    rw [show (z t i : ℝ)/r t - xT t i = ((z t i : ℝ)-r t*xT t i)/r t from by
      field_simp [hR.ne'],abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right (ht i) hR.le
  have hUnit := EPI.Quartet.Asymptotic.unit_limit hScale hr hx.1
  have hPe : ∀ᶠ t in l, Criteria.PlaneNef (Criteria.above (n t)) o
      (Criteria.shiftMarks (w t) (fun _ => true)) (fun _ => true) p := by
    filter_upwards [hUnit.eventually self_mem_nhdsWithin,
      hUnit.eventually hNeighborhood] with t hS hN
    exact EPI.Quartet.Asymptotic.plane p o o (fun _ _ _ => Iff.rfl) _ _ hS hN
  intro η hη
  have hB : ∀ᶠ t in l, B < 2*r t*η := by
    filter_upwards [hr.eventually (eventually_gt_atTop (B/(2*η)))] with t ht
    have h' := (div_lt_iff₀ (show 0 < 2*η by positivity)).mp ht
    nlinarith only [h']
  filter_upwards [hNativeT,hPe,hB,hr.eventually (eventually_gt_atTop 0)] with t hGeo hN hLarge hRt
  intro d w' s'
  have hRow := hRows t d
  unfold ActualSignedDegreeRow at hRow
  obtain ⟨_hClass,_hFrame,_hSec,_hFin,_hHigher,_hχ,hNeg,hPos⟩ := hRow
  constructor
  · intro hsNeg
    exact hNeg 1 (actualFullProperWeight (xT t))
      (fun b : J × Fin 3 => xT t (.inr (b.1,b.2.succ))) hGeo (by
        change (d : ℝ) - (∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
          ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) -
          ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ) < 0 at hsNeg
        simpa only [one_mul] using hsNeg)
  · intro hsPos
    have hEst : (Criteria.normSq (z t) : ℝ) ≤ ((d : ℝ)+3)^2 -
        2*r t*(s'-kappa (xT t)) + B :=
      (actual_original_signed_shifted_adjoint_estimate
        (n t) (nV t) (nH t) (xT t) (r t) c d hRt.le hc
        (hxT t) (hn t) (hNear t)).2
    have hMargin : η ≤ s'-kappa (xT t) := by linarith only [hsPos]
    have hMul := mul_le_mul_of_nonneg_left hMargin (show 0 ≤ 2*r t by positivity)
    have hReal : (Criteria.normSq (z t) : ℝ) < ((d : ℝ)+3)^2 := by
      nlinarith only [hEst,hMul,hLarge]
    have hBig : Criteria.normSq (z t) < (d+3)^2 := by exact_mod_cast hReal
    exact hPos hN hBig

end
end BiranII.OriginalClusterSignedTransitionEndpoints
