import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! Native closed integral curve tests on the actual integral
factorial projective surface. Each actual closed curve, not just
exceptional curves, has its own codimension-one point and literal
Cartier kernel. Its actual restricted degree equals the Chow pairing.
Thus the original real prime tests for an integral line are exactly
nonnegative degree on all such actual closed integral curves. -/
namespace BiranII.NativeClosedIntegralCurvePrimeNef
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_integral_curve_prime_degree
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hX : topologicalKrullDim X = 2)
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k))
    (hC : topologicalKrullDim C = 1) :
    ∃ η : CodimensionOnePoint X,
      i.ker = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
      ∀ L : LineBundleClass X,
        classIntersectionNumber k X L (primeDivisorClass η) =
          LineBundleClass.intersectionNumber k i L := by
  let I := i.ker
  let _ : IsIntegral I.subscheme := IsIntegral.of_isIso i.toImage
  have hCart : I.IsEffectiveCartier :=
    i.isEffectiveCartier_ker_of_topologicalKrullDim_eq k (n := 1)
      (by simpa using hX) (by simpa using hC)
  let η : CodimensionOnePoint X :=
    ⟨I.subschemeι (genericPoint I.subscheme),hCart.coheight_subschemeι_genericPoint⟩
  let J := vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
  have hEq : I = J := I.vanishingIdeal_closure_subschemeι_genericPoint.symm
  have hJ : J.IsEffectiveCartier :=
    isEffectiveCartier_vanishingIdeal_closure_singleton η.property
  have hClass : primeDivisorClass η = (mk hCart.toInvertibleSheaf)⁻¹ := by
    change (mk hJ.toInvertibleSheaf)⁻¹ = _
    exact congrArg (fun a : LineBundleClass X => a⁻¹)
      (LineBundleClass.mk_toInvertibleSheaf_congr hJ hCart hEq.symm)
  refine ⟨η,hEq,?_⟩
  intro L
  rw [hClass,classIntersectionNumber_comm]
  exact classIntersectionNumber_inv_mk_ker k i hi hCart hC.le L

theorem actual_native_real_prime_nef_iff_closed_integral_curve_degree
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hX : topologicalKrullDim X = 2) (L : LineBundleClass X) :
    (∀ η : CodimensionOnePoint X,
      0 ≤ (classIntersectionForm k hX.le).baseChange ℝ
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul L)
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) ↔
    (∀ {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
      (i : C ⟶ X) [IsClosedImmersion i],
      C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
      topologicalKrullDim C = 1 → 0 ≤ LineBundleClass.intersectionNumber k i L) := by
  have hReal (η : CodimensionOnePoint X) :
      (classIntersectionForm k hX.le).baseChange ℝ
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul L)
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) =
        (classIntersectionNumber k X L (primeDivisorClass η):ℝ) := by
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp [zsmul_eq_mul]
  constructor
  · intro h C _ _ i _ hi hC
    obtain ⟨η,_hKer,hPair⟩ := actual_native_closed_integral_curve_prime_degree k hX i hi hC
    have hη := h η
    rw [hReal] at hη
    have hInt : 0 ≤ classIntersectionNumber k X L (primeDivisorClass η) := by
      exact_mod_cast hη
    rw [hPair L] at hInt
    exact hInt
  · intro h η
    let I := vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
    obtain ⟨c,d,hc,hd,hcd⟩ := TauCeti.AlgebraicGeometry.exists_coheight_height k
      (n := 2) (by simpa using hX) (η : X)
    have hc1 : c = 1 := by exact_mod_cast hc.symm.trans η.property
    have hd1 : d = 1 := by omega
    have hHeight : (Order.height (η : X) : WithBot ℕ∞) = 1 := by
      simp only [hd,hd1,ENat.natCast_one,WithBot.coe_one]
    have hDimC : topologicalKrullDim I.subscheme = 1 := by
      change topologicalKrullDim
        (vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)).subscheme = 1
      rw [← topologicalKrullDim_range_of_isPreimmersion (vanishingIdeal _).subschemeι,
        range_subschemeι,coe_support_vanishingIdeal]
      change topologicalKrullDim (closure ({(η : X)} : Set X)) = 1
      exact (TauCeti.height_eq_topologicalKrullDim_closure_singleton (η : X)).symm.trans hHeight
    let _ : IsIntegral I.subscheme := inferInstanceAs (IsIntegral I.subscheme)
    have hDeg : 0 ≤ LineBundleClass.intersectionNumber k I.subschemeι L :=
      h I.subschemeι I.over_eq_subschemeι_comp hDimC
    rw [hReal,classIntersectionNumber_primeDivisorClass_right k hX.le]
    exact_mod_cast hDeg

end
end BiranII.NativeClosedIntegralCurvePrimeNef
