import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Real.Sqrt

/-! Original II Prop2.1 native real Picard class and real curve
intersection readback. Use the actual official integral Picard
pullback map and proper integral curve intersection homomorphism,
extending scalars to ℝ. The exact outer primitive identities then
give the literal real class and curve degree on the same selected
old component. No surrogate intersection or extra geometry. -/
namespace BiranII.NativeRealPicardCurveReadback
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u v w

abbrev NativeRealPic (X : Scheme.{u}) :=
  ℝ ⊗[ℤ] Additive (LineBundleClass X)

def nativeRealPicPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    NativeRealPic Y →ₗ[ℝ] NativeRealPic X :=
  f.picardPullbackLinearMap.baseChange ℝ

theorem actual_native_real_pic_pullback_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    nativeRealPicPullback (f ≫ g) =
      (nativeRealPicPullback f).comp (nativeRealPicPullback g) := by
  unfold nativeRealPicPullback
  rw [Scheme.Hom.picardPullbackLinearMap_comp,LinearMap.baseChange_comp]

def nativeRealCurveDegree (k : Type u) [Field k] {C X : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    (f : C ⟶ X) : NativeRealPic X →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap.comp
    ((intersectionNumberHom k f).toIntLinearMap.baseChange ℝ)

theorem actual_native_real_curve_degree_tmul (k : Type u) [Field k] {C X : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    (f : C ⟶ X) (r : ℝ) (B : LineBundleClass X) :
    nativeRealCurveDegree k f (r ⊗ₜ[ℤ] Additive.ofMul B) =
      r * (intersectionNumber k f B : ℝ) := by
  change TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ
    (((intersectionNumberHom k f).toIntLinearMap.baseChange ℝ)
      (r ⊗ₜ[ℤ] Additive.ofMul B)) = _
  rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul]
  change (intersectionNumber k f B : ℤ) • r = _
  rw [zsmul_eq_mul]
  exact mul_comm _ _

theorem actual_native_real_curve_degree_pullback (k : Type u) [Field k] {C X Y : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    (f : C ⟶ X) (g : X ⟶ Y) (D : NativeRealPic Y) :
    nativeRealCurveDegree k f (nativeRealPicPullback g D) =
      nativeRealCurveDegree k (f ≫ g) D := by
  have hInt : ((intersectionNumberHom k f).toIntLinearMap).comp g.picardPullbackLinearMap =
      (intersectionNumberHom k (f ≫ g)).toIntLinearMap := by
    apply LinearMap.ext
    intro a
    change intersectionNumber k f (g.picardPullbackLinearMap a).toMul =
      intersectionNumber k (f ≫ g) a.toMul
    simp only [Scheme.Hom.toMul_picardPullbackLinearMap_apply,intersectionNumber_def,
      LineBundleClass.pullback_comp]
  have hBC := congrArg
    (fun L : Additive (LineBundleClass Y) →ₗ[ℤ] ℤ => L.baseChange ℝ) hInt
  rw [LinearMap.baseChange_comp] at hBC
  exact congrArg (fun L : NativeRealPic Y →ₗ[ℝ] (ℝ ⊗[ℤ] ℤ) =>
    TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ (L D)) hBC

theorem actual_native_real_outer_class_restriction
    {T X Z Y : Scheme.{u}} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
    (j : T ⟶ Z) (e : T ≅ X) (fY : Z ⟶ Y) (β : X ⟶ Y)
    (V : ι → LineBundleClass Z) (Vold : ι → LineBundleClass X)
    (H : κ → LineBundleClass Z)
    (hBase : e.hom ≫ β = j ≫ fY)
    (hV : ∀ i, LineBundleClass.pullback j (V i) = LineBundleClass.pullback e.hom (Vold i))
    (hH : ∀ a, LineBundleClass.pullback j (H a) = 1)
    (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : κ → ℝ) :
    let Drel : NativeRealPic Z := nativeRealPicPullback fY D₀ +
      (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
      ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (V i)
    let Dold : NativeRealPic X := nativeRealPicPullback β D₀ +
      ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (Vold i)
    nativeRealPicPullback j Drel = nativeRealPicPullback e.hom Dold ∧
    ∀ (k : Type u) [Field k] {C : Scheme.{u}}
      [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
      [RelativeDimensionLE 1 (C ↘ Spec (.of k))] (f : C ⟶ T),
      nativeRealCurveDegree k f (nativeRealPicPullback j Drel) =
        nativeRealCurveDegree k (f ≫ e.hom) Dold := by
  classical
  intro Drel Dold
  have hB0 : nativeRealPicPullback j (nativeRealPicPullback fY D₀) =
      nativeRealPicPullback e.hom (nativeRealPicPullback β D₀) := by
    calc
      _ = nativeRealPicPullback (j ≫ fY) D₀ :=
        (congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic T => L D₀)
          (actual_native_real_pic_pullback_comp j fY)).symm
      _ = nativeRealPicPullback (e.hom ≫ β) D₀ :=
        congrArg (fun g : T ⟶ Y => nativeRealPicPullback g D₀) hBase.symm
      _ = _ := congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic T => L D₀)
        (actual_native_real_pic_pullback_comp e.hom β)
  have hClass : nativeRealPicPullback j Drel = nativeRealPicPullback e.hom Dold := by
    change nativeRealPicPullback j (nativeRealPicPullback fY D₀ +
      (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
      ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (V i)) =
        nativeRealPicPullback e.hom (nativeRealPicPullback β D₀ +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (Vold i))
    have hHSum : nativeRealPicPullback j (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro a _
      simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
        Scheme.Hom.picardPullbackLinearMap_ofMul,hH]
      change nH a ⊗ₜ[ℤ] (0 : Additive (LineBundleClass T)) = 0
      simp only [TensorProduct.tmul_zero]
    have hVSum : nativeRealPicPullback j (∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (V i)) =
        nativeRealPicPullback e.hom (∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (Vold i)) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
        Scheme.Hom.picardPullbackLinearMap_ofMul,hV]
    simp only [map_add,hB0,hHSum,hVSum,add_zero]
  refine ⟨hClass,?_⟩
  intro k _ C _ _ _ _ f
  rw [hClass]
  exact actual_native_real_curve_degree_pullback k f e.hom Dold

end
end BiranII.NativeRealPicardCurveReadback
