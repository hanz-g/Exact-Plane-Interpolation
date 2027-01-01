import BiranIIOriginalClusterSignedTransitionEndpoints
import BiranIIOriginalMovingSignedShiftPerturbation

/-! On the same full original native X, choose actual signed line families for ALL bounded integral offsets in just one marked first direction. The original strict signed endpoints are uniform over this genuinely finite auxiliary shift set. Outside admissible offsets the original weight is retained; in the later actual positive moving-order limit no such fallback occurs. The signed divisor is never clipped. -/
namespace BiranII.OriginalClusterMovingSignedTransitionEndpoints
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
open BiranII.OriginalClusterSignedTransitionEndpoints
open BiranII.OriginalClusterFullNativeIntersections
open BiranII.OriginalFullRetainedRealWeightReadback
open BiranII.OriginalClusterRetainedGeometricNef
open BiranII.OriginalSignedTransitionAdjointNorm
open EPI.Quartet.Asymptotic
open Filter Topology

theorem actual_original_cluster_moving_signed_transition_endpoints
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
    (chosen : J × Fin 3) (K : ℕ) :
    let nH' (δ : Fin (2*K+1)) (t : T) := actualOriginalSignedNearOrderShift chosen (actualOriginalMovingOffset K δ) (nH t)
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
      ∃ M : Fin (2*K+1) → T → ℕ → InvertibleSheaf X,
        (∀ δ t (d : ℕ), ActualSignedDegreeRow p o (n t) (nV t) (nH' δ t) hdim
          (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ)
            (fun i => ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)) (nH' δ t))
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) d (M δ t d)) ∧
        ∀ (η : ℝ), 0 < η → ∀ᶠ t in l, ∀ (δ : Fin (2*K+1)) (d : ℕ),
          let w (j : J) : Orders :=
            ⟨nV t j,(nH' δ t (j,0)).toNat,(nH' δ t (j,1)).toNat,(nH' δ t (j,2)).toNat⟩
          let s : ℝ := (d : ℝ) -
            (∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
              ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) -
            ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH' δ t b : ℝ)
          (s < 0 → Subsingleton Γ((M δ t d).obj,⊤) ∧
            Module.finrank k Γ((M δ t d).obj,⊤) = 0) ∧
          (kappa (xT t) + η ≤ s →
            (∀ j : ℕ, Subsingleton (Cohomology (M δ t d).obj (j+1))) ∧
            Module.finrank k Γ((M δ t d).obj,⊤) +
                BiranII.jetLength (Criteria.vector (n t) w) = BiranII.tri (d+1) ∧
            Scheme.Modules.eulerCharBelow k X (M δ t d).obj 2 =
                (Module.finrank k Γ((M δ t d).obj,⊤) : ℤ)) := by
  classical
  intro nH' I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,_hRows⟩ :=
    actual_original_cluster_signed_degree_rows p hp o s hs a e hKeep hOther hCoe hRatio
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  have hSafe (δ : Fin (2*K+1)) (t : T) (b : J × Fin 3) : -1 ≤ nH' δ t b :=
    shifted_near_order_ge chosen (actualOriginalMovingOffset K δ) (nH t) (hn t) b
  have hNear' (δ : Fin (2*K+1)) (t : T) (i : Labels I J) :
      |(actualSignedRetainedOrders (n t) (nV t) (nH' δ t) i : ℝ)-r t*xT t i| ≤ c+(K:ℝ) :=
    actual_original_moving_signed_shift_perturbation (n t) (nV t) (nH t) chosen K δ
      (xT t) (r t) c (hNear t) i
  have hFam (δ : Fin (2*K+1)) :
      ∃ M : T → ℕ → InvertibleSheaf X,
        (∀ t (d : ℕ), ActualSignedDegreeRow p o (n t) (nV t) (nH' δ t) hdim
          (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (d : ℤ)
            (fun i => ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)) (nH' δ t))
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) d (M t d)) ∧
        ∀ (η : ℝ), 0 < η → ∀ᶠ t in l, ∀ d : ℕ,
          let w (j : J) : Orders :=
            ⟨nV t j,(nH' δ t (j,0)).toNat,(nH' δ t (j,1)).toNat,(nH' δ t (j,2)).toNat⟩
          let s : ℝ := (d : ℝ) -
            (∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
              ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) -
            ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH' δ t b : ℝ)
          (s < 0 → Subsingleton Γ((M t d).obj,⊤) ∧
            Module.finrank k Γ((M t d).obj,⊤) = 0) ∧
          (kappa (xT t) + η ≤ s →
            (∀ j : ℕ, Subsingleton (Cohomology (M t d).obj (j+1))) ∧
            Module.finrank k Γ((M t d).obj,⊤) +
                BiranII.jetLength (Criteria.vector (n t) w) = BiranII.tri (d+1) ∧
            Scheme.Modules.eulerCharBelow k X (M t d).obj 2 =
                (Module.finrank k Γ((M t d).obj,⊤) : ℤ)) := by
    obtain ⟨_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,hEnd⟩ :=
      actual_original_cluster_native_signed_transition_endpoints p hp o s hs a e hKeep hOther
        hCoe hRatio l xT x hxT hx hxLim r hr (c+(K:ℝ)) (by positivity) n nV (nH' δ)
        (hSafe δ) (hNear' δ)
    obtain ⟨M,hM,_hConv,hE⟩ := hEnd hNative
    exact ⟨M,hM,hE⟩
  choose M hM hE using hFam
  exact ⟨M,hM,fun η hη => eventually_all.mpr (fun δ => hE δ η hη)⟩

end
end BiranII.OriginalClusterMovingSignedTransitionEndpoints
