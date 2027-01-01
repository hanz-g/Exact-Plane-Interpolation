import BiranIIActualOriginalCollisionPropositionFiveThreePath
import BiranIIOriginalCollisionTwistPathBound
import BiranIIActualOriginalCollisionCommonOrderReadback
import BiranIIActualOriginalCollisionInnerDefectComparison
import BiranIINativeOfficialOrdinaryMarkedWeightedEuler

/-! Paper II, Prop.5.3, final fixed-twist clause. For the complete original series and every
tuple k, exhibit the prescribed finite path whose *printed kernel bound* is at most the printed
B(k), with H_J the actual same marked outer blowup H0 and beta/gamma the actual same ordinary
inner marked plane H0/H1. At k_i=0 the lower polynomial kernel is zero, so the comparison does
not assume negative vanishing. -/
namespace BiranII.NativeOriginalCollisionPropositionFiveThreeFixedTwist
open AlgebraicGeometry CategoryTheory Scheme.Modules Module LinearMap
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPIPaperI.CriticalNativeUnitPullbackStructural
open NativeOriginalCollisionAllDegree NativeOriginalCollisionPropositionFiveThreePath
open NativeOriginalCollisionAffineCoefficient NativeOriginalCollisionJetReadback
open NativeOriginalEtaleCollisionFrame NativeGlobalAffineFrameMarkedEvaluation
open NativeActualInvertibleCofinalFrames NativeOriginalMarkChartDomain
open NativeHeterogeneousCollisionArcRank NativeOriginalCollisionCommonOrderReadback
open NativeOriginalCollisionInnerDefectComparison
open OriginalCollisionPathTrace OriginalCollisionPathStepRank
open OriginalCollisionTwistPathSchedule OriginalCollisionTwistPathBound
open OriginalSurfaceAffineLabel BiranII.JointGluing
open BiranII.OriginalFiniteFirstOrdinaryEuler
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def nativeCollisionActualOuterH
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) {I : Type u} [Fintype I] [DecidableEq I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y)) (d : I → ℕ) (J : Finset I) : ℤ :=
  let D : Y.IdealSheafData := ⨅ i, (m i).ker
  let b := D.blowupToBase
  let K : Y.IdealSheafData := ∏ i, (m i).ker^(d i+if i ∈ J then 1 else 0)
  let _ : D.blowup.Over (Spec (CommRingCat.of k)) := ⟨b ≫ (Y ↘ Spec (CommRingCat.of k))⟩
  finrank k Γ(siteTensor ((pullback b).obj M) (K.comap b).sheaf,⊤)

def nativeCollisionActualInnerBeta
    {k : Type u} [Field k] {I : Type u} [Fintype I] (n : I → ℕ) (p : I → k × k) (d : ℕ) : ℕ :=
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
  finrank k Γ(originalFiniteProjectiveWeightedLine p n ((d : ℤ)-1),⊤)

def nativeCollisionActualInnerGamma
    {k : Type u} [Field k] {I : Type u} [Fintype I] (n : I → ℕ) (p : I → k × k) (d : ℕ) : ℕ :=
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
  finrank k (Cohomology (originalFiniteProjectiveWeightedLine p n (d : ℤ)) 1)

def nativeCollisionActualFixedTwistValue
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) {I : Type u} [Fintype I] [DecidableEq I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y)) {C : I → Type u} [∀ i, Fintype (C i)]
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k) (twist : I → ℕ) (J : Finset I) : ℤ :=
  defects (nativeCollisionActualOuterH M m twist)
    (fun i => (jetLength (n i) : ℤ)-tri (twist i))
    (fun i => (nativeCollisionActualInnerBeta (n i) (p i) (twist i) : ℤ))
    (fun i => (nativeCollisionActualInnerGamma (n i) (p i) (twist i) : ℤ)) J

theorem actual_original_proposition_five_three_fixed_twist
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsProper (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M)
    {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    {C : I → Type u} [∀ i, Fintype (C i)]
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k) (hp : ∀ i, Function.Injective (p i))
    (twist : I → ℕ) :
    let V : Submodule k Γ(M,⊤) := ⊤
    let α := originalCollisionTwistPathOrder twist
    let A := originalCollisionTwistPathActive twist
    ∃ b : ℤ, maximumAt (nativeCollisionActualFixedTwistValue M m n p twist) b ∧
      ∃ N : ℕ, originalCollisionTwistCutoff twist < N ∧ ∃ r : ℕ → ℕ,
        α 0 = (fun _ => 0) ∧
        (∀ t < N, (A t).Nonempty ∧ α (t+1) = originalCollisionAdvance (α t) (A t)) ∧
        (∀ t, nativeCollisionPathMinimum M V m n p (α t) (A t) (r t)) ∧
        nativeCollisionPathFlag M V m (α N) = ⊥ ∧
        (∀ i j, α N i ≤ j → actualCollisionInnerGradedSize (n i) (p i) j = 0) ∧
        nativeCollisionPathKernelBound M V m α r N ≤ b := by
  classical
  intro V α A
  let π := Y ↘ Spec (CommRingCat.of k)
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 _
  let _ : IsSeparated π := inferInstance
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i, IsClosedImmersion (m i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (m i) (hm i)
  have hFrames := actual_native_genuine_invertible_hasCofinalFrames M hM
  let _ : M.IsFinitePresentation :=
    (BiranII.NativeCofinalLineOfficialInvertible.actual_native_cofinal_line_finitePresentation_and_quasicoherent M hFrames).1
  let _ : Module.Finite k (Cohomology M 0) := AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k M 0
  let _ : Module.Finite k Γ(M,⊤) := Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Y M)
  let _ : FiniteDimensional k V := inferInstance
  obtain ⟨Ar,alg,v,hv,hOpen,owns,coord,_avoid,hEt,_hKer,⟨ef⟩⟩ :=
    framed_charts π m hm M hFrames distinct
  let _ : ∀ i, Algebra k (Ar i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let B : I → CommAlgCat.{u} k := fun i => CommAlgCat.of k (Ar i)
  let q₀ (i : I) : Ar i →ₐ[k] k := originalSurfaceAffinePointCoeff
    (v := v i) (p := m i) (π := π) (hp := owns i) (hv := hv i) (hpk := hm i)
  have hq₀ (i : I) : Spec.map (CommRingCat.ofHom (q₀ i).toRingHom) ≫ v i = m i :=
    original_surface_affine_point_reads_label
      (v := v i) (p := m i) (π := π) (hp := owns i) (hv := hv i) (hpk := hm i)
  let e (i : I) := Classical.choice (actual_native_open_range_frame_to_affine_chart (v i) M (ef i))
  have hDom (i : I) := actual_original_mark_chart_domain_finiteType π (B i) (v i) (hv i) (q₀ i)
  let _ : ∀ i, IsDomain (Ar i) := fun i => (hDom i).2.1
  let _ : ∀ i, Algebra.FiniteType k (Ar i) := fun i => (hDom i).2.2
  let _ : ∀ i, IsNoetherianRing (Ar i) := fun i => Algebra.FiniteType.isNoetherianRing k (Ar i)
  have hEt' (i : I) : (coord i).toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hEt i)
  choose T _hx _hy hSpan using fun i => actual_native_etale_collision_frame (coord i) (hEt' i)
  let c (i : I) : V →ₗ[k] Ar i :=
    (nativeActualGlobalAffineFrameCoefficientMap k (Ar i) (v i) (hv i) M (e i)).comp V.subtype
  let F := heterogeneousCollisionTaylor B T c q₀
  have hC (i : I) : Function.Injective (c i) := by
    let x : Spec (CommRingCat.of (Ar i)) := PrimeSpectrum.comap (q₀ i).toRingHom (⊥ : PrimeSpectrum k)
    have hV : ((v i).opensRange : Set Y).Nonempty :=
      ⟨v i x,Scheme.Hom.mem_opensRange.mpr ⟨x,rfl⟩⟩
    exact (actual_native_global_affine_frame_coefficient_injective k (Ar i)
      (v i) (hv i) hV M hFrames (e i)).comp (Submodule.subtype_injective V)
  have hEx (i : I) : ∃ q, exhausted (F i) (layerAt (n i) (p i)) q :=
    simultaneous_exhaustion (_root_.id : (Ar i →ₐ[k] k) → Ar i →ₐ[k] k)
      (c i) (T i) (q₀ i) (n i) (p i) (hC i) (hSpan i (q₀ i)) (hp i)
  have hFlag (i : I) (j : ℕ) : actualCollisionOrderFlag k M V (m i) j = orderFlag (F i) j := by
    have f := (actual_native_collision_marked_jet_readback k (Ar i) (v i) (hv i)
      M (e i) (coord i) (hEt' i) (m i) (q₀ i) (hq₀ i) j V).1
    exact f.trans (flag_is_fat (_root_.id : (Ar i →ₐ[k] k) → Ar i →ₐ[k] k)
      (c i) (T i) (q₀ i) (cotangent_euler (T i) (q₀ i) (hSpan i (q₀ i))) j).symm
  have hCommon (a : I → ℕ) :
      nativeCollisionPathFlag M V m a = originalCollisionPathFlag F a := by
    unfold nativeCollisionPathFlag originalCollisionPathFlag
    exact congrArg (fun U : I → Submodule k V => ⨅ i, U i) (funext fun i => hFlag i (a i))
  have hCommonRank (a : I → ℕ) :
      finrank k (nativeCollisionPathFlag M V m a) =
        finrank k (originalCollisionPathFlag F a) :=
    congrArg (fun U : Submodule k V => finrank k U) (hCommon a)
  have hInner (i : I) (j : ℕ) :
      actualCollisionInnerGradedSize (n i) (p i) j = innerSize (layerAt (n i) (p i)) j := by
    unfold actualCollisionInnerGradedSize
    rw [← previous_sites (n i) (p i) (j+1),← previous_sites (n i) (p i) j]
    exact Nat.sub_eq_of_eq_add (symbol_step (layerAt (n i) (p i)) j).symm
  obtain ⟨N,hN,r,hr,hEnd,hTail,J,hBound⟩ :=
    actual_original_collision_path_through_twists_bound F n p hEx twist
  have hMin (t : ℕ) : nativeCollisionPathMinimum M V m n p (α t) (A t) (r t) := by
    have h := hr t
    unfold originalCollisionStepMinimum originalCollisionStepValue at h
    unfold nativeCollisionPathMinimum
    simpa only [hCommonRank,hInner] using h
  let H := nativeCollisionActualOuterH M m twist
  let a (i : I) : ℤ := (jetLength (n i) : ℤ)-tri (twist i)
  let βp (i : I) : ℤ := planeDim (n i) (p i) (twist i)
  let β (i : I) : ℤ := nativeCollisionActualInnerBeta (n i) (p i) (twist i)
  let γ (i : I) : ℤ := nativeCollisionActualInnerGamma (n i) (p i) (twist i)
  let ci (i : I) : ℤ := innerSize (layerAt (n i) (p i)) (twist i)
  have hH (J : Finset I) : H J =
      finrank k (originalCollisionPathFlag F (originalCollisionAdvance twist J)) := by
    have hA : originalCollisionAdvance twist J = fun i => twist i + if i ∈ J then 1 else 0 := by
      funext i
      by_cases hi : i ∈ J <;> simp [originalCollisionAdvance,hi]
    have h : (finrank k (nativeCollisionPathFlag M V m
        (fun i => twist i + if i ∈ J then 1 else 0)) : ℤ) = H J :=
      congrArg (fun a : ℕ => (a : ℤ))
        (actual_original_collision_complete_common_order_hZero M hFrames m hm distinct
          (fun i => twist i + if i ∈ J then 1 else 0))
    rw [hCommonRank] at h
    rw [hA]
    exact h.symm
  have hData (i : I) : planeDim (n i) (p i) (twist i) ≤
      nativeCollisionActualInnerBeta (n i) (p i) (twist i) ∧
      ci i = a i + βp i - γ i :=
    actual_original_collision_inner_defect_comparison (p i) (hp i) (n i) (twist i)
  have hc (i : I) : ci i = a i + βp i - γ i := (hData i).2
  have hBpoly : nativeCollisionPathKernelBound M V m α r N ≤
      (∑ i, planeDim (n i) (p i) (twist i) : ℕ) + H J -
      ∑ i ∈ Finset.univ \ J, ci i := by
    unfold nativeCollisionPathKernelBound
    rw [hH J]
    simpa only [hCommonRank] using hBound
  rw [Nat.cast_sum] at hBpoly
  have hPoly : nativeCollisionPathKernelBound M V m α r N ≤ defects H a βp γ J := by
    rw [defect_formula H hc J,corner,← add_sub_assoc]
    exact hBpoly
  have hMon : defects H a βp γ J ≤ defects H a β γ J := by
    have hSum : ∑ i ∈ J, βp i ≤ ∑ i ∈ J, β i :=
      Finset.sum_le_sum (fun i _ => Int.ofNat_le.mpr (hData i).1)
    unfold defects
    omega
  let E := nativeCollisionActualFixedTwistValue M m n p twist
  obtain ⟨Jmax,_hMem,hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset I)) E
    Finset.univ_nonempty
  let b := E Jmax
  refine ⟨b,⟨fun J => hMax J (Finset.mem_univ J),⟨Jmax,rfl⟩⟩,
    N,hN,r,actual_original_collision_twist_path_zero twist,?_,hMin,?_,?_,?_⟩
  · intro t _
    exact ⟨actual_original_collision_twist_path_nonempty twist t,
      actual_original_collision_twist_path_advance twist t⟩
  · exact (hCommon _).trans hEnd
  · intro i j hj
    exact (hInner i j).trans (hTail i j hj)
  · exact hPoly.trans (hMon.trans (hMax J (Finset.mem_univ J)))

end
end BiranII.NativeOriginalCollisionPropositionFiveThreeFixedTwist
