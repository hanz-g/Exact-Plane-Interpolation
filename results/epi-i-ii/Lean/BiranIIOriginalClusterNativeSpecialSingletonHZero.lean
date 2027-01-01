import BiranIIOriginalClusterMovingSingletonSignedTransitionEndpoints
import BiranIIOriginalMovingOrderTransitionMajorant
import BiranIIOriginalSignedTransitionEulerBound
import BiranIIOriginalClusterSignedDegreeRowReadback
import BiranIIOriginalSingletonPolynomialHZeroTransition

/-! Original §11.1 on the same literal full X with actual selected proper singleton. Only this ordinary order moves; all labelled near orders remain unchanged, including negative signed ones. Use the verified finite proper-offset line family before every error tolerance and the actual corrected singleton rank inequality. -/
namespace BiranII.OriginalClusterNativeSpecialSingletonHZero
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
open BiranII.OriginalMovingSingletonProperShift BiranII.OriginalMovingOrderTransitionMajorant
open BiranII.OriginalMovingSingletonPlaneRank
open BiranII.OriginalClusterMovingSingletonSignedTransitionEndpoints
open BiranII.OriginalSingletonPolynomialHZeroTransition
open EPI.Endpoint
theorem actual_original_cluster_native_special_singleton_HZero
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
    (chosen : I)
    (hMoveConv : ∀ (n : I → ℕ) (w : J → Orders) (d h : ℕ),
      let F (b : ℕ) := EPI.Endpoint.dimensions p
        (actualOriginalMovingSingletonOrder n chosen b) o w (d+1)
      2*F (h+1) ≤ F h+F (h+2)+1)
    {T : Type v} (l : Filter T)
    (xT : T → Input I J) (x : Input I J)
    (hxT : ∀ t, xT t ∈ slice (Labels I J)) (hx : x ∈ slice (Labels I J))
    (hxLim : Tendsto xT l (𝓝 x)) (hκx : 0 < kappa x)
    (hvx : 0 < x (.inl chosen))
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
          2*(H₀ t d : ℝ)/r t ≤ S t d+xT t (.inl chosen)+ε := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let label : Labels I J := .inl chosen
  let v₀ := x label
  have hv₀ : 0 < v₀ := hvx
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(kappa x+v₀+4)/v₀)
  have hKReal : kappa x+v₀+4 < (K:ℝ)*(v₀/2) := by
    have hh := (div_lt_iff₀ hv₀).mp hK
    nlinarith only [hh]
  let n' (δ : Fin (2*K+1)) (t : T) := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) (n t)
  let δ₀ : Fin (2*K+1) := ⟨K,by omega⟩
  have hShift₀ (t : T) :
      actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ₀) (n t) = n t := by
    change n' δ₀ t = n t
    funext i
    by_cases hi : i=chosen <;>
      simp [n',actualOriginalSignedProperOrderShift,actualOriginalMovingOffset,δ₀,hi]
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hBound⟩ :=
    actual_original_cluster_moving_singleton_signed_transition_endpoints p hp o s hs a e hKeep hOther hCoe hRatio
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
  let Euler (δ : Fin (2*K+1)) (t : T) (d : ℕ) : ℤ :=
    Scheme.Modules.eulerCharBelow k X (M δ t d).obj 2
  have hEulerExact : ∀ (δ : Fin (2*K+1)) (t : T) (d : ℕ),
      let n' := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) (n t)
      2*Euler δ t d = 2*((d+2).choose 2 : ℤ) -
        (∑ i : I ⊕ J, ((Sum.elim n' (nV t) : I ⊕ J → ℕ) i : ℤ) *
          (((Sum.elim n' (nV t) : I ⊕ J → ℕ) i : ℤ)+1)) -
        ∑ r : J × Fin 3, nH t r*(nH t r+1) := by
    intro δ t d
    exact (hRows δ t d).2.2.2.2.2.1
  have hPolyEnds : ∀ (η : ℝ), 0 < η → ∀ᶠ t in l, ∀ (δ : Fin (2*K+1)) (d : ℕ),
      let n' := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) (n t)
      let w (j : J) : Orders :=
        ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
      let s : ℝ := (d : ℝ) -
        (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i *
          ((Sum.elim n' (nV t) : I ⊕ J → ℕ) i : ℝ)) -
        ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ)
      let F := EPI.Endpoint.dimensions p n' o w (d+1)
      (s < 0 → F=0) ∧
      (kappa (xT t) + η ≤ s →
        F + BiranII.jetLength (Criteria.vector n' w) = BiranII.tri (d+1) ∧
        Euler δ t d = (F : ℤ)) := by
    intro η hη
    filter_upwards [hEnds η hη] with t hFt
    intro δ d N W S' F
    have hLin := (hRows δ t d).2.2.1
    change Nonempty (Γ((M δ t d).obj,⊤) ≃ₗ[k] planeSystem p N o d W) at hLin
    obtain ⟨E⟩ := hLin
    have hRank : Module.finrank k Γ((M δ t d).obj,⊤)=F := E.finrank_eq
    constructor
    · intro hNeg
      exact hRank.symm.trans ((hFt δ d).1 hNeg).2
    · intro hPos
      obtain ⟨_hHigher,hRankLength,hEuler⟩ := (hFt δ d).2 hPos
      change Module.finrank k Γ((M δ t d).obj,⊤)+BiranII.jetLength (Criteria.vector N W)=
        BiranII.tri (d+1) at hRankLength
      change Euler δ t d = (Module.finrank k Γ((M δ t d).obj,⊤):ℤ) at hEuler
      rw [hRank] at hRankLength hEuler
      exact ⟨hRankLength,hEuler⟩
  exact original_singleton_polynomial_HZero_transition p o chosen hMoveConv l xT x
    hxT hxLim hκx hvx r hr c A₀ hc hA₀ n nV nH hNear K hKReal Euler hEulerExact hPolyEnds

end
end BiranII.OriginalClusterNativeSpecialSingletonHZero
