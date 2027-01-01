import BiranIINativeFiniteWeightedLineEvaluation
import BiranIINativeModuleProductSections
import BiranIINativeFiniteSchematicUnionLineRow
import BiranIINativeCohomologyFiniteProduct
import BiranIINativeClosedImmersionCohomology
import BiranIINativeMarkedFatPointAffineQuotient
import BiranIINativeClosedIdealLineExact
import EPIActualNativeFrameTransport
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Actual higher cohomology of a cofinally framed line with weighted
closed sections over a local ring. Each actual marked power thickening
is affine because the entire local spectrum lies in any affine
neighbourhood of its closed point under the given mark. The finite
CRT is proved as a module isomorphism, not merely a global-section
identity; hence positive cohomology of the native closed restriction
vanishes by affine acyclicity. In particular the horizontal marks over
the actual complete DVR need not be zero-dimensional or flasque. -/
namespace BiranII.NativeLocalClosedMarkedHigherCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineEvaluationCRT
open BiranII.NativeFiniteWeightedLineEvaluation BiranII.NativeModuleProductSections
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeCohomologyFiniteProduct
open BiranII.NativeClosedImmersionCohomology BiranII.NativeMarkedFatPointAffineQuotient
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeClosedIdealLineExact BiranII.NativeIdealLineMultiplication
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_local_closed_mark_power_isAffine
    (R : Type u) [CommRing R] [IsLocalRing R] {Y : Scheme.{u}}
    (m : Spec (CommRingCat.of R) ⟶ Y) [IsClosedImmersion m] (n : ℕ) :
    IsAffine (m.ker ^ n).subscheme := by
  let x : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  obtain ⟨A,j,hj,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := Y) (U := ⊤) (TopologicalSpace.Opens.mem_top (m x))
  let _ : IsOpenImmersion j := hj
  let U : Y.Opens := j.opensRange
  have hMark : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    have hxU : m x ∈ U := (Scheme.Hom.mem_opensRange (f := j)).mpr hx
    have hy : y ∈ m ⁻¹ᵁ U :=
      (IsLocalRing.specializes_closedPoint (R := R) y).mem_open (m ⁻¹ᵁ U).isOpen
        ((Scheme.Hom.mem_preimage m).mpr hxU)
    exact (Scheme.Hom.mem_opensRange (f := j)).mp ((Scheme.Hom.mem_preimage m).mp hy)
  let r : A ⟶ CommRingCat.of R := Spec.preimage (IsOpenImmersion.lift j m hMark)
  have hr : Spec.map r ≫ j = m :=
    (congrArg (fun f : Spec (CommRingCat.of R) ⟶ Spec A => f ≫ j)
      (Spec.map_preimage (IsOpenImmersion.lift j m hMark))).trans
      (IsOpenImmersion.lift_fac j m hMark)
  obtain ⟨e,_⟩ := actual_native_marked_fat_point_affine_quotient r m j hr n
  exact IsAffine.of_isIso e.inv

theorem actual_native_disjoint_closed_line_product_iso
    {Y : Scheme.{u}} {ι : Type v} [Finite ι] (I : Y.IdealSheafData)
    (J : ι → Y.IdealSheafData) (hI : I = ⨅ i, J i) (h : ∀ i, I ≤ J i)
    (hD : Pairwise (fun i j => J i ⊔ J j = ⊤)) (M : Y.Modules)
    (hM : HasNativeCofinalFrames M) :
    ∃ e : nativePushPullLine I.subschemeι M ≅
        ∏ᶜ (fun i => nativePushPullLine (J i).subschemeι M),
      ∀ i, e.hom ≫ Pi.π (fun j => nativePushPullLine (J j).subschemeι M) i =
        actualClosedLineRestriction (h i) M := by
  let _ : Small.{u} ι := native_union_finite_index_small ι
  let F : ι → Y.Modules := fun i => nativePushPullLine (J i).subschemeι M
  let a : nativePushPullLine I.subschemeι M ⟶ ∏ᶜ F :=
    Pi.lift (fun i => actualClosedLineRestriction (h i) M)
  have ha (i : ι) : a ≫ Pi.π F i = actualClosedLineRestriction (h i) M := by
    change Pi.lift (fun j : ι => actualClosedLineRestriction (h j) M) ≫ Pi.π F i =
      actualClosedLineRestriction (h i) M
    rw [Pi.lift_comp_π]
  let _ : IsIso a := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let b : Γ(∏ᶜ F,U) → (∀ i, Γ(F i,U)) := fun z i => (Pi.π F i).app U z
    have hb : Function.Bijective b := actual_native_module_product_sections_bijective F U
    let D := nativeClosedLineEvaluationCRTLinearEquiv I J hI h hD M hM U
    have hRead (z : Γ(nativePushPullLine I.subschemeι M,U)) :
        b (a.app U z) = D z := by
      funext i
      change (a ≫ Pi.π F i).app U z = (actualClosedLineRestriction (h i) M).app U z
      exact congrArg (fun g : nativePushPullLine I.subschemeι M ⟶ F i => g.app U z) (ha i)
    constructor
    · intro x y hxy
      apply D.injective
      exact (hRead x).symm.trans ((congrArg b hxy).trans (hRead y))
    · intro z
      refine ⟨D.symm (b z),hb.injective ?_⟩
      exact (hRead _).trans (D.apply_symm_apply _)
  refine ⟨asIso a,?_⟩
  intro i
  change a ≫ Pi.π F i = actualClosedLineRestriction (h i) M
  exact ha i

theorem actual_native_local_closed_marked_target_higher_zero
    (R : Type u) [CommRing R] [IsLocalRing R] {Y : Scheme.{u}}
    (rY : Y ⟶ Spec (CommRingCat.of R))
    {ι : Type v} (s : Finset ι)
    (m : ι → (Spec (CommRingCat.of R) ⟶ Y))
    (hClosed : ∀ a, IsClosedImmersion (m a))
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥Y)
      (((m b).ker).support : Set ↥Y)))
    (w : ι → ℕ) (K : Y.IdealSheafData) (hK : K = ∏ a ∈ s, (m a).ker ^ w a)
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) (n : ℕ) :
    Subsingleton (Cohomology (nativePushPullLine K.subschemeι M) (n+1)) := by
  let _ : Y.Over (Spec (CommRingCat.of R)) := ⟨rY⟩
  let _ : ∀ a, IsClosedImmersion (m a) := hClosed
  let J : s → Y.IdealSheafData := fun a => (m a.val).ker ^ w a.val
  obtain ⟨hI,hD⟩ := actual_native_finite_weighted_line_ideal_inputs s
    (fun a => (m a).ker) w K hK hd
  let h : ∀ i, K ≤ J i := fun i => hI.le.trans (iInf_le J i)
  obtain ⟨e,_⟩ := actual_native_disjoint_closed_line_product_iso K J hI h hD M hM
  let F : s → Y.Modules := fun i => nativePushPullLine (J i).subschemeι M
  have hF (a : s) : Subsingleton (Cohomology (F a) (n+1)) := by
    let Z := (J a).subscheme
    let i : Z ⟶ Y := (J a).subschemeι
    let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J a).subschemeι)
    let _ : IsAffine Z := actual_native_local_closed_mark_power_isAffine R (m a.val) (w a.val)
    let N : Z.Modules := (Scheme.Modules.pullback i).obj M
    let _ : Z.Over (Spec (CommRingCat.of R)) := ⟨i ≫ rY⟩
    let _ : i.IsOver (Spec (CommRingCat.of R)) := ⟨rfl⟩
    let _ : N.IsQuasicoherent := (actual_native_cofinal_line_finitePresentation_and_quasicoherent N
      (pullback_hasNativeCofinalFrames i M hM)).2
    let E := nativeCohomologyPushforwardBaseLinearEquiv i R N (n+1)
    have hN : Subsingleton (Cohomology N (n+1)) :=
      Scheme.Modules.subsingleton_cohomology_succ_of_isAffine N n
    change Subsingleton (Cohomology ((pushforward i).obj N) (n+1))
    exact ⟨fun x y => E.injective (hN.elim _ _)⟩
  let E := (cohomologyBaseLinearEquivOfIso R e (n+1)).trans
    (nativeCohomologyFiniteProductLinearEquiv R F (n+1))
  exact ⟨fun x y => E.injective (funext fun a => (hF a).elim _ _)⟩

theorem actual_native_local_closed_marked_base_higher_cohomology
    (R : Type u) [CommRing R] [IsLocalRing R] {Y : Scheme.{u}}
    (rY : Y ⟶ Spec (CommRingCat.of R))
    {ι : Type v} (s : Finset ι)
    (m : ι → (Spec (CommRingCat.of R) ⟶ Y))
    (hClosed : ∀ a, IsClosedImmersion (m a))
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥Y)
      (((m b).ker).support : Set ↥Y)))
    (w : ι → ℕ) (K : Y.IdealSheafData) (hK : K = ∏ a ∈ s, (m a).ker ^ w a)
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) (n : ℕ) :
    let _ : Y.Over (Spec (CommRingCat.of R)) := ⟨rY⟩
    ∃ E : Cohomology (siteTensor M K.sheaf) (n+2) ≃ₗ[R] Cohomology M (n+2),
      ∀ x, E x = cohomologyMapBaseLinear R Y (nativeIdealLineMultiplication K M) (n+2) x := by
  intro overY
  let _ : Y.Over (Spec (CommRingCat.of R)) := overY
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K M hM
  let S := ShortComplex.mk (nativeIdealLineMultiplication K M)
    (nativePushPullLineUnit K.subschemeι M) hz
  have hS₀ : S.ShortExact := hS
  have h0 : Subsingleton (Cohomology S.X₃ (n+1)) :=
    actual_native_local_closed_marked_target_higher_zero R rY s m hClosed hd w K hK M hM n
  have h1 : Subsingleton (Cohomology S.X₃ (n+2)) :=
    actual_native_local_closed_marked_target_higher_zero R rY s m hClosed hd w K hK M hM (n+1)
  let f := cohomologyMapBaseLinear R Y S.f (n+2)
  have hf : Function.Bijective f := by
    simpa only [f,coe_cohomologyMapBaseLinear] using
      (cohomologyMap_f_bijective hS₀ (n+1) (n+2) rfl h0 h1)
  exact ⟨LinearEquiv.ofBijective f hf,fun x => rfl⟩

end
end BiranII.NativeLocalClosedMarkedHigherCohomology
