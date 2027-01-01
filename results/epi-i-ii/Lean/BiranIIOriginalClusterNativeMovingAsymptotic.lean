import BiranIIOriginalClusterUniformMovingMarkedSpecialBounds
import BiranIIOriginalMuTwoDisjunctionPolynomialTest
import EPI.CriteriaCommon

/-! Original §11.1 moving-direction bound on the same actual marked X, for an actual chosen positive near-ray coefficient v. Exact growth-filter limit and BOTH retained strict margins with this v (not an arbitrary smaller μ). Corrected order-convexity is the genuine geometric conclusion on the chosen moved roster. -/
namespace BiranII.OriginalClusterNativeMovingAsymptotic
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
open BiranII.OriginalClusterAlignedNativeRoster
open BiranII.OriginalSignedTransitionCriticalInputs
open BiranII.OriginalClusterOrderAtSigned
open EPI.Quartet.Criteria
open EPIShared.ActualAtSitesMatrix
open BiranII.OriginalClusterUniformMovingMarkedSpecialBounds
theorem actual_original_cluster_native_moving_asymptotic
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
    (hκ : 0 < kappa x) (hvx : 0 < x (.inr (chosen.1,chosen.2.succ))) (hPos : ∀ j, 0 < excess x j)
    (hMargin : kappa x+2*(x (.inr (chosen.1,chosen.2.succ))) < (∑ j, excess x j) ∨
      ∃ h : J, kappa x+(x (.inr (chosen.1,chosen.2.succ))) < excess x h)
    (F : Type*) [Field F] [CharZero F] :
    let _r (t : T) := EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))
    let _xT (t : T) := transform (unit (totalWeight (n t) (q t)))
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
      ∀ᶠ t in l, Simultaneous F (totalWeight (n t) (q t)) := by
  classical
  intro r xT I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let A₀ : ℝ := (Fintype.card (Labels I J) : ℝ)+3
  obtain ⟨hSame,hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hUniform⟩ :=
    actual_original_cluster_uniform_moving_marked_special_bounds p hp o s hs a e
      hKeep hOther hCoe hRatio chosen hMoveConv l q hAlign n hR hr x hx hLim hκ hvx A₀ (by positivity)
  refine ⟨hSame,hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX Geo hNative
  obtain ⟨ε,hε,hMarginε⟩ : ∃ ε : ℝ, 0 < ε ∧
      (kappa x+2*(x (.inr (chosen.1,chosen.2.succ)))+3*ε < (∑ j, excess x j) ∨
        ∃ h : J, kappa x+(x (.inr (chosen.1,chosen.2.succ)))+6*ε < excess x h) := by
    rcases hMargin with hs|⟨h,hh⟩
    · refine ⟨((∑ j, excess x j)-(kappa x+2*(x (.inr (chosen.1,chosen.2.succ)))))/6,?_ ,Or.inl ?_⟩ <;>
        linarith only [hs]
    · refine ⟨(excess x h-(kappa x+(x (.inr (chosen.1,chosen.2.succ)))))/12,?_,Or.inr ⟨h,?_⟩⟩ <;>
        linarith only [hh]
  have hTK : Tendsto (fun t => kappa (xT t)) l (𝓝 (kappa x)) := by
    have hc : Continuous (fun y : Input I J => kappa y) := by
      unfold kappa
      fun_prop
    exact hc.continuousAt.tendsto.comp hLim
  have hTE (j : J) : Tendsto (fun t => excess (xT t) j) l (𝓝 (excess x j)) :=
    (continuous_excess j).continuousAt.tendsto.comp hLim
  have hκev : ∀ᶠ t in l, 0 < kappa (xT t) := hTK.eventually (lt_mem_nhds hκ)
  have hTM : Tendsto (fun t => (xT t (.inr (chosen.1,chosen.2.succ)))) l (𝓝 ((x (.inr (chosen.1,chosen.2.succ))))) := by
    have hc : Continuous (fun y : Input I J => y (.inr (chosen.1,chosen.2.succ))) := by
      fun_prop
    exact hc.continuousAt.tendsto.comp hLim
  have hMev : ∀ᶠ t in l,
      kappa (xT t)+2*(xT t (.inr (chosen.1,chosen.2.succ)))+3*ε ≤ (∑ j, excess (xT t) j) ∨
        ∃ h : J, kappa (xT t)+(xT t (.inr (chosen.1,chosen.2.succ)))+6*ε < excess (xT t) h := by
    rcases hMarginε with hs|⟨h,hh⟩
    · have hES : Tendsto (fun t => ∑ j, excess (xT t) j) l (𝓝 (∑ j, excess x j)) :=
        tendsto_finsetSum _ fun j _ => hTE j
      have hML : Tendsto (fun t => kappa (xT t)+2*(xT t (.inr (chosen.1,chosen.2.succ)))+3*ε) l
          (𝓝 (kappa x+2*(x (.inr (chosen.1,chosen.2.succ)))+3*ε)) :=
        (hTK.add (tendsto_const_nhds.mul hTM)).add tendsto_const_nhds
      exact (hML.eventually_lt hES hs).mono fun _ ht => Or.inl ht.le
    · have hML : Tendsto (fun t => kappa (xT t)+(xT t (.inr (chosen.1,chosen.2.succ)))+6*ε) l
          (𝓝 (kappa x+(x (.inr (chosen.1,chosen.2.succ)))+6*ε)) :=
        (hTK.add hTM).add tendsto_const_nhds
      exact (hML.eventually_lt (hTE h) hh).mono fun _ ht => Or.inr ⟨h,ht⟩
  have hAbove : ∀ᶠ t in l, ∀ j, 8/r t < excess (xT t) j := by
    apply eventually_all.mpr
    intro j
    exact (negligible hr 8).eventually_lt (hTE j) (hPos j)
  have hErr : ∀ᶠ t in l, 14*(Fintype.card J : ℝ)/r t < ε :=
    (negligible hr (14*(Fintype.card J : ℝ))).eventually_lt tendsto_const_nhds hε
  have hFour : ∀ᶠ t in l, 4/r t < ε :=
    (negligible hr 4).eventually_lt tendsto_const_nhds hε
  have hLarge : ∀ᶠ t in l, 2 < r t := hr.eventually (eventually_gt_atTop 2)
  have hAll := hUniform hNative ε hε
  filter_upwards [hκev,hMev,hAbove,hErr,hFour,hLarge,hAll] with t hκt hMt htE hEt h4t hLt htB
  have hRt : 0 < r t := hR t
  have hEach (j : J) : 0 ≤ excess (xT t) j :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hRt.le).trans (htE j).le
  have hHeights : Heights (q t) := by
    intro j _hj
    have hh := actual_original_transformed_height_error (n t) (q t) (r t) hRt j
    change |((q t j).v.core.h : ℝ)-r t*excess (xT t) j| ≤ 4 at hh
    have h8 := (div_lt_iff₀ hRt).mp (htE j)
    have hH : (4 : ℝ) ≤ ((q t j).v.core.h : ℝ) := by
      linarith only [(abs_le.mp hh).1,h8]
    exact_mod_cast hH
  have hTest (d : ℕ) (hd : |(d : ℝ)-r t| ≤ A₀) : PolynomialTest p (n t) (q t) d :=
    actual_original_mu_two_disjunction_polynomial_test p (n t) (q t) d (r t) ε
      ((xT t (.inr (chosen.1,chosen.2.succ)))) hRt hε hHeights hEt.le h4t.le hκt.le hEach hMt
      (fun A B C hAB h0 h1 => htB ⟨(A,B,C),hAB⟩ d hd h0 h1)
  obtain ⟨k₀,hk⟩ := critical_exists (jetLength (totalWeight (n t) (q t)))
  have hCr := actual_original_critical_degree_radius_bound (totalWeight (n t) (q t)) k₀ hk
  cases k₀ with
  | zero =>
    have hLow : r t-2 < (0 : ℝ) := hCr.1
    exfalso
    linarith only [hLow,hLt]
  | succ k₀ =>
    have hD₀ : |(k₀ : ℝ)-r t| ≤ A₀ := hCr.2.2 k₀ (Or.inl rfl)
    have hD₁ : |((k₀+1 : ℕ) : ℝ)-r t| ≤ A₀ := hCr.2.2 (k₀+1) (Or.inr rfl)
    have hLo := polynomial_gluing p (n t) (q t) k₀ hp (hTest k₀ hD₀) F
    have hHi := polynomial_gluing p (n t) (q t) (k₀+1) hp (hTest (k₀+1) hD₁) F
    exact critical_principal (K := F) hk
      ⟨(genericExact_iff_primeTest (K := F) _ _).mp hLo,
        fun _ => (genericExact_iff_primeTest (K := F) _ _).mp hHi⟩

end
end BiranII.OriginalClusterNativeMovingAsymptotic
