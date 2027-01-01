import BiranIIActualNativeIntegralCurveHZeroDegreeBound
import BiranIIActualNativeRealNefSectionNonnegative
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction

/-! Original Prop 4.5, native degree-one prime bound. A nef integral
class tests every effective class, hence a negatively paired line
has no section. For an isotropic nef F and actual native prime C
with F·C=1, every section of tF injects into the degree-t line on C.
All geometry, including the possibly singular reduced integral
prime closure, is the actual Chow prime on the same surface. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_integral_nef_negative_hZero
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (F A : LineBundleClass X)
    (hN : ∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X F (primeDivisorClass η))
    (hNeg : classIntersectionNumber k X F A < 0) :
    betti k A 0 = 0 := by
  let P : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F
  have hEval (B : LineBundleClass X) :
      (classIntersectionForm k hdim).baseChange ℝ P
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul B) = (classIntersectionNumber k X F B : ℝ) := by
    change (classIntersectionForm k hdim).baseChange ℝ
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul B) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp [zsmul_eq_mul]
  have hN' (η : CodimensionOnePoint X) : 0 ≤
      (classIntersectionForm k hdim).baseChange ℝ P
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := by
    rw [hEval]
    exact_mod_cast hN η
  by_contra h0
  have h := actual_native_real_nef_section_nonnegative k hdim P hN' A (Nat.pos_of_ne_zero h0)
  rw [hEval] at h
  have hn : 0 ≤ classIntersectionNumber k X F A := by exact_mod_cast h
  exact (not_lt_of_ge hn) hNeg

theorem actual_native_nef_isotropic_degree_one_prime_hZero_bound
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (F : LineBundleClass X)
    (hN : ∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X F (primeDivisorClass η))
    (hIso : classIntersectionNumber k X F F = 0)
    (η : CodimensionOnePoint X)
    (hη : classIntersectionNumber k X F (primeDivisorClass η) = 1) (t : ℕ) :
    betti k (F ^ (t : ℤ)) 0 ≤ t+1 := by
  classical
  let C : LineBundleClass X := primeDivisorClass η
  let I : X.IdealSheafData := vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
  have hCart : I.IsEffectiveCartier := isEffectiveCartier_vanishingIdeal_closure_singleton η.property
  have hIC : mk hCart.toInvertibleSheaf = C⁻¹ := by
    have h : C = (mk hCart.toInvertibleSheaf)⁻¹ := primeDivisorClass_def η
    rw [h,inv_inv]
  let _ : IsIntegral I.subscheme := isIntegral_subscheme_vanishingIdeal_closure_singleton (η : X)
  let _ := overClosed k I
  let _ : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hdimC : topologicalKrullDim I.subscheme ≤ 1 :=
    hCart.topologicalKrullDim_subscheme_le (d:=1) hdim
  let A := LineBundleClass.pullback I.subschemeι F
  have hA : A.eulerDegree k = 1 := by
    have h := classIntersectionNumber_primeDivisorClass_right k hdim η F
    change classIntersectionNumber k X F C = LineBundleClass.intersectionNumber k I.subschemeι F at h
    rw [LineBundleClass.intersectionNumber_def] at h
    exact h.symm.trans hη
  obtain ⟨L,hL⟩ := mk_surjective (F ^ (t : ℤ))
  let Q := L.tensorProduct hCart.toInvertibleSheaf
  have hQ : mk Q = F ^ (t : ℤ) * C⁻¹ := by
    change mk (L.tensorProduct hCart.toInvertibleSheaf) = _
    rw [mk_tensorProduct,hL,hIC]
  have hNeg : classIntersectionNumber k X F (mk Q) < 0 := by
    rw [hQ,classIntersectionNumber_mul_right k hdim,
      classIntersectionNumber_zpow_right k hdim,hIso,mul_zero,
      classIntersectionNumber_inv_right k hdim]
    change 0 + -(classIntersectionNumber k X F (primeDivisorClass η)) < 0
    rw [hη]
    norm_num
  have hZero := actual_native_integral_nef_negative_hZero k hdim F (mk Q) hN hNeg
  rw [betti_mk] at hZero
  let _ : Module.Finite k (Cohomology Q.obj 0) := finite_cohomology_of_isProper k Q.obj 0
  have hSub : Subsingleton (Cohomology Q.obj 0) :=
    (Module.finrank_eq_zero_iff_of_free k _).mp hZero
  let LC : InvertibleSheaf I.subscheme := (InvertibleSheaf.pullback I.subschemeι).obj L
  have hLC : LC.eulerDegree k = (t : ℤ) := by
    have h := classIntersectionNumber_primeDivisorClass_right k hdim η (mk L)
    change classIntersectionNumber k X (mk L) C = LineBundleClass.intersectionNumber k I.subschemeι (mk L) at h
    rw [LineBundleClass.intersectionNumber_mk] at h
    change ((InvertibleSheaf.pullback I.subschemeι).obj L).eulerDegree k = (t : ℤ)
    rw [← h,hL,classIntersectionNumber_zpow_left k hdim]
    change (t : ℤ) * classIntersectionNumber k X F (primeDivisorClass η) = _
    rw [hη,mul_one]
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  let S := ShortComplex.mk (nativeIdealLineMultiplication I L.obj)
    (nativePushPullLineUnit I.subschemeι L.obj) hz
  have hExact : S.ShortExact := hS
  have hSub' : Subsingleton (Cohomology S.X₁ 0) := hSub
  have hInj : Function.Injective (cohomologyMapBaseLinear k X S.g 0) := by
    rw [coe_cohomologyMapBaseLinear]
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz'
    obtain ⟨w,rfl⟩ := (exact_cohomologyMap_cohomologyMap hExact 0 z).mp hz'
    rw [hSub'.elim w 0,map_zero]
  let e := I.subschemeι.cohomologyPushforwardBaseLinearEquiv k LC.obj 0
  let f : Cohomology L.obj 0 →ₗ[k] Cohomology LC.obj 0 :=
    e.toLinearMap.comp (cohomologyMapBaseLinear k X S.g 0)
  have hf : Function.Injective f := e.injective.comp hInj
  let _ : Module.Finite k (Cohomology LC.obj 0) := finite_cohomology_of_isProper k LC.obj 0
  have hRank := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hRankZ : (Module.finrank k (Cohomology L.obj 0) : ℤ) ≤
      (Module.finrank k (Cohomology LC.obj 0) : ℤ) := by exact_mod_cast hRank
  have hLCnonneg : 0 ≤ LC.eulerDegree k := by rw [hLC]; positivity
  have hBound := actual_native_integral_curve_hZero_degree_bound k hdimC A hA LC hLCnonneg
  rw [hLC] at hBound
  rw [← hL,betti_mk]
  exact_mod_cast (hRankZ.trans hBound)

end
end BiranII.JointOrdinary
