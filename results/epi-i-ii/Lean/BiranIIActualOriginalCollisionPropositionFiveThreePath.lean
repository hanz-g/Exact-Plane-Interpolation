import BiranIIActualOriginalCollisionAllDegree
import BiranIIOriginalCollisionPathMovingHasse
import BiranIIOriginalCollisionPathBoundSums
import BiranIINativeHeterogeneousCollisionArcRank
import BiranIINativeHeterogeneousCollisionTupleReadback
import BiranIINativeActualInvertibleCofinalFrames
import BiranIIJointFramedRoster
import BiranIINativeOriginalMarkChartDomain
import BiranIINativeOriginalRosterConfigurationOpen

/-! Paper II, Proposition 5.3, actual original arbitrary finite path. Choose genuine framed
étale charts at the original marked centres, retain the same original subspace V, and open the
actual flattened native Hasse matrix on the original ordered configuration. The two printed sums
and their equal excess are actual native kernel/cokernel dimensions. The fixed-twist B(k)
comparison is a separate theorem on the very same intrinsic order flags. -/
namespace BiranII.NativeOriginalCollisionPropositionFiveThreePath
open AlgebraicGeometry CategoryTheory Scheme.Modules Module LinearMap
open EPI.ActualOpenDualFrame EPIPaperI.CriticalNativeUnitPullbackStructural
open NativeOriginalCollisionAllDegree NativeOriginalCollisionAffineCoefficient
open NativeOriginalCollisionJetReadback NativeOriginalEtaleCollisionFrame
open NativeGlobalAffineFrameMarkedEvaluation NativeClosedLineDiagram
open NativeWeightedLineKernel NativePushforwardGlobalSectionsCokernel
open NativeActualInvertibleCofinalFrames NativeOriginalMarkChartDomain
open NativeOrderedSchemePower NativeOrderedDistinctConfiguration
open NativeOriginalRosterConfigurationOpen NativeAffineMarkParameterRing
open NativeHeterogeneousCollisionArcRank NativeHeterogeneousCollisionTupleReadback
open OriginalCollisionPathTrace OriginalCollisionPathStepRank
open OriginalCollisionPathMovingHasse OriginalCollisionPathBoundSums
open OriginalSurfaceAffineLabel BiranII.JointGluing
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

def nativeCollisionPathFlag
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    {I : Type u} (m : I → (Spec (CommRingCat.of k) ⟶ Y)) (α : I → ℕ) :
    Submodule k V :=
  ⨅ i, actualCollisionOrderFlag k M V (m i) (α i)

def nativeCollisionPathMinimum
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    {I : Type u} [DecidableEq I] (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    {C : I → Type u} (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k)
    (α : I → ℕ) (A : Finset I) (r : ℕ) : Prop :=
  let value (B : Finset A) : ℤ :=
    (finrank k (nativeCollisionPathFlag M V m α) : ℤ) -
      finrank k (nativeCollisionPathFlag M V m
        (originalCollisionAdvance α (originalCollisionPathSubset A B))) +
      ∑ i ∈ Finset.univ \ B, (actualCollisionInnerGradedSize (n i.val) (p i.val) (α i.val) : ℤ)
  (∀ B : Finset A, (r : ℤ) ≤ value B) ∧ ∃ B : Finset A, value B = r

def nativeCollisionPathKernelBound
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    {I : Type u} (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    (α : ℕ → I → ℕ) (r : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ t ∈ Finset.range N, ((finrank k (nativeCollisionPathFlag M V m (α t)) : ℤ) -
    finrank k (nativeCollisionPathFlag M V m (α (t+1))) - r t)

def nativeCollisionPathCokernelBound
    {k : Type u} [Field k] {I : Type u} {C : I → Type u}
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k)
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (r : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ t ∈ Finset.range N, (((∑ i : A t, actualCollisionInnerGradedSize
    (n i.val) (p i.val) (α t i.val) : ℕ) : ℤ) - r t)

def nativeCollisionPathTupleBounds
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    {I : Type u} [Fintype I] (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    {C : I → Type u} [∀ i, Fintype (C i)]
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k)
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (r : ℕ → ℕ) (N : ℕ)
    (newMarks : (Σ i,C i) → (Spec (CommRingCat.of k) ⟶ Y)) : Prop :=
  let D := (nativeGroundWeightedTupleEval k (Finset.univ : Finset (Σ i,C i))
    (fun z => (newMarks z).ker) (allOrders n) M).comp V.subtype
  let W := ∀ z : (Finset.univ : Finset (Σ i,C i)),
    Γ(nativePushPullLine ((newMarks z.val).ker^allOrders n z.val).subschemeι M,⊤)
  let K := nativeCollisionPathKernelBound M V m α r N
  let H := nativeCollisionPathCokernelBound n p α A r N
  Module.Finite k W ∧ finrank k W = jetLength (allOrders n) ∧
    (∑ t ∈ Finset.range N,r t) ≤ finrank k (range D) ∧
    (finrank k (ker D) : ℤ) ≤ K ∧ (finrank k (W ⧸ range D) : ℤ) ≤ H ∧
    K - finrank k (ker D) = H - finrank k (W ⧸ range D) ∧
    K - finrank k (ker D) = (finrank k (range D) : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ)

theorem actual_original_proposition_five_three_path_rank
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsProper (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M)
    (V : Submodule k Γ(M,⊤)) [FiniteDimensional k V]
    {I : Type u} [Fintype I] [DecidableEq I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    {C : I → Type u} [∀ i, Fintype (C i)]
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k) (hp : ∀ i, Function.Injective (p i))
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = originalCollisionAdvance (α t) (A t))
    (_hActive : ∀ t < N, (A t).Nonempty)
    (hEnd : nativeCollisionPathFlag M V m (α N) = ⊥)
    (hTail : ∀ i j, α N i ≤ j → actualCollisionInnerGradedSize (n i) (p i) j = 0) :
    let π := Y ↘ Spec (CommRingCat.of k)
    let s := Fintype.card (Σ i,C i)
    ∃ r : ℕ → ℕ,
      (∀ t, nativeCollisionPathMinimum M V m n p (α t) (A t) (r t)) ∧
      ∃ G : (orderedPower π s).Opens,
        Dense (G : Set (orderedPower π s)) ∧
        Dense ((orderedDistinctOpen π s).ι ⁻¹' (G : Set (orderedPower π s))) ∧
        ∀ (t : Spec (CommRingCat.of k) ⟶ orderedPower π s)
          (_ht : t ≫ orderedGround π s = 𝟙 (Spec (CommRingCat.of k)))
          (x : Spec (CommRingCat.of k)), t x ∈ G →
          nativeCollisionPathTupleBounds M V m n p α A r N
            (fun z => t ≫ orderedProjection π s (Fintype.equivFin (Σ i,C i) z)) := by
  classical
  intro π s
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 _
  let _ : IsSeparated π := inferInstance
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i, IsClosedImmersion (m i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (m i) (hm i)
  have hFrames := actual_native_genuine_invertible_hasCofinalFrames M hM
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
  have hEt' (i : I) : (coord i).toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hEt i)
  choose T _hx _hy hSpan using fun i => actual_native_etale_collision_frame (coord i) (hEt' i)
  let c (i : I) : V →ₗ[k] Ar i :=
    (nativeActualGlobalAffineFrameCoefficientMap k (Ar i) (v i) (hv i) M (e i)).comp V.subtype
  let F := heterogeneousCollisionTaylor B T c q₀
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
  let L := FractionRing (PowerSeries k)
  obtain ⟨r,hr,P,⟨g,hg⟩,hGood⟩ :=
    actual_original_collision_path_moving_Hasse_bound L F n p α A N h0 hStep
  have hMin (t : ℕ) : nativeCollisionPathMinimum M V m n p (α t) (A t) (r t) := by
    have h := hr t
    unfold originalCollisionStepMinimum originalCollisionStepValue at h
    unfold nativeCollisionPathMinimum
    simpa only [hCommonRank,hInner] using h
  have hFormal : (∑ t ∈ Finset.range N,r t) +
      finrank L (ker (genericMap L (FixedTwist.moving n (fun i => (g i).symm ∘ p i)
        (heterogeneousCollisionTaylor B T c q₀)))) ≤ finrank k V := hGood g hg
  have hEnd' : originalCollisionPathFlag F (α N) = ⊥ := (hCommon _).symm.trans hEnd
  have hTail' (i : I) (j : ℕ) (hj : α N i ≤ j) :
      innerSize (layerAt (n i) (p i)) j = 0 := (hInner i j).symm.trans (hTail i j hj)
  have hSums := actual_original_collision_two_path_sums F n p hp α A r N h0 hStep hEnd' hTail'
  have hKsum : nativeCollisionPathKernelBound M V m α r N =
      (finrank k V : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ) := by
    unfold nativeCollisionPathKernelBound
    simpa only [hCommonRank] using hSums.1
  have hHsum : nativeCollisionPathCokernelBound n p α A r N =
      (jetLength (allOrders n) : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ) := by
    unfold nativeCollisionPathCokernelBound
    simpa only [hInner] using hSums.2
  obtain ⟨δ,hδ,hRank⟩ :=
    actual_native_heterogeneous_collision_arc_rank_open B T c n (fun i => (hDom i).2.1)
      (fun i => (hDom i).2.2) q₀ (fun i => (g i).symm ∘ p i) L
  let _ : ∀ z : Σ i,C i, IsOpenImmersion (v z.1) := fun z => hOpen z.1
  obtain ⟨G,hDense,hDistinctOpen,hRead⟩ :=
    actual_original_roster_dense_rank_open π (fun z : Σ i,C i => B z.1)
      (fun z => v z.1) (fun z => hv z.1) (fun z => (hDom z.1).2.1)
        (fun z => (hDom z.1).2.2) δ hδ
  refine ⟨r,hMin,G,hDense,hDistinctOpen,?_⟩
  intro t ht x hx
  have hAlg : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact Algebra.algebraMap_self_apply
  have hSelf : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [hAlg,Spec.map_id]
  obtain ⟨q,hQ,hProj⟩ := (hRead k t (ht.trans hSelf.symm) x).mp hx
  have hMarks : (fun z : Σ i,C i => t ≫ orderedProjection π s (Fintype.equivFin (Σ i,C i) z)) =
      (fun z : Σ i,C i => Spec.map (CommRingCat.ofHom (q z).toRingHom) ≫ v z.1) :=
    funext hProj
  rw [hMarks]
  unfold nativeCollisionPathTupleBounds
  intro D W K H
  have hNative := actual_native_heterogeneous_collision_tuple_readback B v hv M e coord hEt' T hSpan V q n
  have hKer : ker D = ker (heterogeneousCollisionChartJets B T c n q) := hNative.1
  have hFin : Module.Finite k W := hNative.2.1
  let _ : Module.Finite k W := hFin
  have hLen : finrank k W = jetLength (allOrders n) := hNative.2.2
  have hN := hRank q hQ
  have hBound : (∑ t ∈ Finset.range N,r t) + finrank k (ker D) ≤ finrank k V := by
    rw [hKer]
    omega
  have hR := D.finrank_range_add_finrank_ker
  have hC : finrank k (W ⧸ range D) + finrank k (range D) = finrank k W :=
    (range D).finrank_quotient_add_finrank
  have hK : K = (finrank k V : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ) := hKsum
  have hH : H = (jetLength (allOrders n) : ℤ) - (∑ t ∈ Finset.range N,r t : ℕ) := hHsum
  refine ⟨hFin,hLen,?_ ,?_ ,?_ ,?_ ,?_⟩ <;> omega

end
end BiranII.NativeOriginalCollisionPropositionFiveThreePath
