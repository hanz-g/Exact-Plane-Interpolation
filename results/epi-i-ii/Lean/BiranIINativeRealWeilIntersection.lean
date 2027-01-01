import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Analysis.Real.Sqrt

/-! Positive Weil cycles test the real scalar extension of the actual
Chow surface intersection form. This supplies the real, not merely
integral, effectivity step in the original nef criterion. -/
namespace BiranII.NativeRealWeilIntersection
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

/-- Expand the actual real intersection with a Weil Cartier class by its
actual codimension-one prime components. The real class is arbitrary. -/
theorem actual_native_real_weil_intersection
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (N : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (D : SchemeWeilDivisor X) :
    ((classIntersectionForm k hdim).baseChange ℝ) N ((1 : ℝ) ⊗ₜ[ℤ] Scheme.CartierDivisor.weilToLineBundleClassHom X D) =
      D.sum (fun η n => (n : ℝ) * ((classIntersectionForm k hdim).baseChange ℝ) N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.primeDivisorClass η))) := by
  classical
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let t := TensorProduct.mk ℤ ℝ (Additive (LineBundleClass X)) (1 : ℝ)
  let e : Additive (LineBundleClass X) →+ ℝ :=
    (B N).toAddMonoidHom.comp t.toAddMonoidHom
  let F : SchemeWeilDivisor X →+ ℝ :=
    e.comp (Scheme.CartierDivisor.weilToLineBundleClassHom X)
  change F D = _
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun η _ => ?_
  change e (Scheme.CartierDivisor.weilToLineBundleClassHom X
    (Finsupp.single η (D η))) = (D η : ℝ) *
      e (Additive.ofMul (LineBundleClass.primeDivisorClass η))
  rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single,
    ← LineBundleClass.primeDivisorClass_def, map_zsmul, zsmul_eq_mul]

/-- Native positivity on every prime divisor gives positivity on every
actual effective Weil divisor, with no integrality constraint on N. -/
theorem actual_native_real_effective_weil_intersection_nonnegative
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (N : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (D : SchemeWeilDivisor X)
    (hnef : ∀ η : CodimensionOnePoint X, 0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.primeDivisorClass η)))
    (hD : 0 ≤ D) :
    0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N ((1 : ℝ) ⊗ₜ[ℤ] Scheme.CartierDivisor.weilToLineBundleClassHom X D) := by
  rw [actual_native_real_weil_intersection k hdim N D]
  change 0 ≤ ∑ η ∈ D.support, (D η : ℝ) * ((classIntersectionForm k hdim).baseChange ℝ) N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.primeDivisorClass η))
  apply Finset.sum_nonneg
  intro η _
  have hη : 0 ≤ D η := WeilDivisor.coeff_nonneg hD η
  exact mul_nonneg (by exact_mod_cast hη) (hnef η)

end
end BiranII.NativeRealWeilIntersection
