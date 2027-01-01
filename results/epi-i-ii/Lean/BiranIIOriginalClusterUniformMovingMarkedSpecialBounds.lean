import BiranIIOriginalClusterNativeSpecialMovingBounds
import BiranIIOriginalClusterAlignedNativeRoster
import BiranIIOriginalSignedTransitionCriticalInputs
import EPI.AsymptoticLimits

/-! Uniform actual original signed special systems across every selector and chamber, with a positive chosen first-direction moving coefficient on the fixed actual moved marked surface. Same physical roster, exact signed rounding; apply the genuine variable-step moving bound to every selection and use the original eventually_each argument. -/
namespace BiranII.OriginalClusterUniformMovingMarkedSpecialBounds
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
open EPI.Endpoint
open BiranII.OriginalClusterNativeSpecialMovingBounds
open BiranII.OriginalClusterAlignedNativeRoster
open BiranII.OriginalSignedTransitionCriticalInputs
open BiranII.OriginalClusterOrderAtSigned
open EPI.Quartet.Criteria
theorem actual_original_cluster_uniform_moving_marked_special_bounds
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
    (q : T → J → Cluster k) (hAlign : ∀ t j, aligned (q t j) (o j))
    (n : T → I → ℕ)
    (hR : ∀ t, 0 < EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t)))
    (hr : Tendsto (fun t => EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) l atTop)
    (x : Input I J) (hx : x ∈ slice (Labels I J))
    (hLim : Tendsto (fun t => transform (unit (totalWeight (n t) (q t)))) l (𝓝 x))
    (hκ : 0 < kappa x) (hvx : 0 < x (.inr (chosen.1,chosen.2.succ))) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) :
    let r (t : T) := EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))
    let xT (t : T) := transform (unit (totalWeight (n t) (q t)))
    let Sel (t : T) := {z : Finset (Odd (q t)) × Finset (Odd (q t)) × Finset (Even (q t)) //
        Disjoint z.1 z.2.1}
    let δ (t : T) (z : Sel t) (j : J) : ℤ := by
      classical
      exact if lowers (q t) z.val.2.1 j then -1 else
        if raises (q t) z.val.1 z.val.2.2 j then 1 else 0
    let nV (t : T) (z : Sel t) (j : J) : ℕ := (((q t j).v.l : ℤ)+δ t z j).toNat
    let nH (t : T) (z : Sel t) (b : J × Fin 3) : ℤ :=
      (![ ((q t b.1).v.p : ℤ),((q t b.1).v.q : ℤ),((q t b.1).v.r : ℤ)] : Fin 3 → ℤ) b.2 -
        δ t z b.1
    let w (t : T) (z : Sel t) := orderAt (q t) z.val.1 z.val.2.1 z.val.2.2
    let H₀ (t : T) (z : Sel t) (d : ℕ) := EPI.Endpoint.dimensions p (n t) (q t) (w t z) (d+1)
    let L (t : T) (z : Sel t) := BiranII.jetLength (Criteria.vector (n t) (w t z))
    let H₁ (t : T) (z : Sel t) (d : ℕ) := H₀ t z d+L t z-BiranII.tri (d+1)
    let S (t : T) (z : Sel t) (d : ℕ) :=
      (d : ℝ)-(∑ i, xT t i*(actualSignedRetainedOrders (n t) (nV t z) (nH t z) i : ℝ))
    let Bound (ε : ℝ) (t : T) (z : Sel t) : Prop := ∀ d : ℕ,
      |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t z d → 0 < H₁ t z d →
      0 ≤ S t z d ∧ S t z d < kappa (xT t)+ε ∧
      2*(H₀ t z d : ℝ)/r t ≤ S t z d+xT t (.inr (chosen.1,chosen.2.succ))+ε ∧
      2*(H₁ t z d : ℝ)/r t ≤ kappa (xT t)-S t z d+xT t (.inr (chosen.1,chosen.2.succ))+ε ∧
      ((2*H₀ t z d+L t z-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤ kappa (xT t)/2+xT t (.inr (chosen.1,chosen.2.succ))+ε
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (O : J → Cluster k) (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (O r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m o r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    (∀ t, m (q t) = m o) ∧
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((m o r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let Geo (y : Input I J) : Prop :=
        NativeRetainedRealNef k hdim
          (originalFiniteTwoStageRealClass p (m o) hCart₁ hCart₂ 1
            (actualFullProperWeight y) (fun b : J × Fin 3 => y (.inr (b.1,b.2.succ))))
      (∀ᶠ y in 𝓝[slice (Labels I J)] x, Geo y) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ z : Sel t, Bound ε t z := by
  classical
  intro r xT Sel δ nV nH w H₀ L H₁ S Bound I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  have hSame (t : T) : m (q t) = m o :=
    actual_original_aligned_clusters_same_native_full_roster p (q t) o s a e hKeep (hAlign t)
  refine ⟨hSame,?_⟩
  have hXT (t : T) : xT t ∈ slice (Labels I J) := by
    have hRt : 0 < r t := hR t
    let v : Input I J := unit (totalWeight (n t) (q t))
    have hv (i : Labels I J) : 0 ≤ v i := by
      change 0 ≤ (totalWeight (n t) (q t) i : ℝ)/r t
      exact div_nonneg (Nat.cast_nonneg _) hRt.le
    refine ⟨(isometry _).trans (unit_square _ hRt),?_⟩
    rintro (i|⟨j,b⟩)
    · exact hv (.inl i)
    · change 0 ≤ hadamard (fun i => v (.inr (j,i))) b
      fin_cases b
      · change 0 ≤ (v (.inr (j,0))+v (.inr (j,1))+v (.inr (j,2))+v (.inr (j,3)))/2
        exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hv _) (hv _)) (hv _)) (hv _)) (by norm_num)
      · change 0 ≤ |v (.inr (j,0))+v (.inr (j,1))-v (.inr (j,2))-v (.inr (j,3))|/2
        exact div_nonneg (abs_nonneg _) (by norm_num)
      · change 0 ≤ |v (.inr (j,0))+v (.inr (j,2))-v (.inr (j,1))-v (.inr (j,3))|/2
        exact div_nonneg (abs_nonneg _) (by norm_num)
      · change 0 ≤ |v (.inr (j,0))+v (.inr (j,3))-v (.inr (j,1))-v (.inr (j,2))|/2
        exact div_nonneg (abs_nonneg _) (by norm_num)
  let emptySel (t : T) : Sel t := ⟨(∅,∅,∅),Finset.disjoint_empty_left _⟩
  have hSel (t : T) (z : Sel t) :
      (∀ b, -1 ≤ nH t z b) ∧
      (fun j => (⟨nV t z j,(nH t z (j,0)).toNat,(nH t z (j,1)).toNat,
        (nH t z (j,2)).toNat⟩ : Orders)) = w t z ∧
      ∀ i, |(actualSignedRetainedOrders (n t) (nV t z) (nH t z) i : ℝ)-
        r t*xT t i| ≤ 2 :=
    actual_original_signed_modified_rounding_bound (n t) (q t) z.val.1 z.val.2.1 z.val.2.2
      z.property (r t) (hR t)
  have hAll (z : ∀ t, Sel t) :=
    actual_original_cluster_native_special_moving_bounds p hp o s hs a e
      hKeep hOther hCoe hRatio chosen hMoveConv l xT x hXT hx hLim hκ hvx r hr 2 A₀
      (by norm_num) hA₀ n (fun t => nV t (z t)) (fun t => nH t (z t))
      (fun t => (hSel t (z t)).1) (fun t => (hSel t (z t)).2.2)
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,_hDefault⟩ := hAll emptySel
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  have hForChoice (z : ∀ t, Sel t) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, Bound ε t (z t) := by
    obtain ⟨_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,hLocal⟩ := hAll z
    obtain ⟨_M,_hRows,_hRead,hSpecial⟩ := hLocal hNative
    intro ε hε
    refine (hSpecial ε hε).mono ?_
    intro t ht d hd h₀ h₁
    let w' (j : J) : Orders :=
      ⟨nV t (z t) j,(nH t (z t) (j,0)).toNat,(nH t (z t) (j,1)).toNat,
        (nH t (z t) (j,2)).toNat⟩
    let H' := EPI.Endpoint.dimensions p (n t) o w' (d+1)
    let L' := BiranII.jetLength (Criteria.vector (n t) w')
    let S' := (d : ℝ)-((∑ i : I ⊕ J, actualFullProperWeight (xT t) i *
      ((Sum.elim (n t) (nV t (z t)) : I ⊕ J → ℕ) i : ℝ))+
      ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t (z t) b : ℝ))
    have hW : w' = w t (z t) := (hSel t (z t)).2.1
    have hSys : EPI.Endpoint.series p (n t) o (w t (z t)) (d+1) =
        EPI.Endpoint.series p (n t) (q t) (w t (z t)) (d+1) := by
      ext f
      simp only [EPI.Endpoint.mem_series,(hAlign t _).holds]
    have hH : H' = H₀ t (z t) d := by
      unfold H' H₀ EPI.Endpoint.dimensions
      rw [hW,hSys]
    have hL : L' = L t (z t) := by
      unfold L' L
      rw [hW]
    have hS : S' = S t (z t) d :=
      congrArg (fun v : ℝ => (d : ℝ)-v)
        (actual_original_signed_pair_readback (n t) (nV t (z t)) (nH t (z t)) (xT t)).symm
    have hB : 0 < H' → 0 < H'+L'-BiranII.tri (d+1) →
        0 ≤ S' ∧ S' < kappa (xT t)+ε ∧
        2*(H' : ℝ)/r t ≤ S'+xT t (.inr (chosen.1,chosen.2.succ))+ε ∧
        2*((H'+L'-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤ kappa (xT t)-S'+xT t (.inr (chosen.1,chosen.2.succ))+ε ∧
        ((2*H'+L'-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤ kappa (xT t)/2+xT t (.inr (chosen.1,chosen.2.succ))+ε :=
      ht.2 d hd
    rw [hH,hL,hS] at hB
    exact hB h₀ h₁
  intro ε hε
  exact eventually_each emptySel fun z => hForChoice z ε hε

end
end BiranII.OriginalClusterUniformMovingMarkedSpecialBounds
