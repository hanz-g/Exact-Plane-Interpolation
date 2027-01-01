import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Prop 4.5: the literal real primitive class and its integral
positive multiple are the SAME Chow class up to scalar in the native
base-changed Picard tensor. Integral nefness follows by the native
bilinear form, without repeating any coordinate pairing calculation. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_rational_total_transform_integral_nef
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2) {n : ℕ}
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
    (w : Fin n → ℝ) (d : ℤ) (m : Fin n → ℤ)
    (hd : 0 < d) (hm : ∀ i, (m i : ℝ) = (d : ℝ)*w i)
    (hN : ∀ η : CodimensionOnePoint X, 0 ≤
      (classIntersectionForm k hdim).baseChange ℝ
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) :
    ∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X
      (H^d * ∏ i, E i ^ (-m i)) (primeDivisorClass η) := by
  classical
  let F : LineBundleClass X := H^d * ∏ i,E i ^ (-m i)
  let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
  have hAdd : Additive.ofMul F =
      d • Additive.ofMul H + ∑ i, (-(m i)) • Additive.ofMul (E i) := by
    change Additive.ofMul (H^d * ∏ i,E i ^ (-m i)) = _
    simp only [ofMul_mul,ofMul_zpow,ofMul_prod]
  have hTmul (z : ℤ) (L : LineBundleClass X) :
      (1 : ℝ) ⊗ₜ[ℤ] (z • Additive.ofMul L) =
        (z : ℝ) ⊗ₜ[ℤ] Additive.ofMul L := by
    rw [← TensorProduct.smul_tmul]
    simp only [zsmul_eq_mul,mul_one]
  have hHead : (1 : ℝ) ⊗ₜ[ℤ] (d • Additive.ofMul H) =
      (d : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H) := by
    rw [hTmul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  have hTerm (i : Fin n) :
      (1 : ℝ) ⊗ₜ[ℤ] ((-(m i)) • Additive.ofMul (E i)) =
        (d : ℝ) • ((-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)) := by
    rw [hTmul,Int.cast_neg,hm i,TensorProduct.smul_tmul',smul_eq_mul]
    congr 1
    ring
  have hSum : (∑ i, (1 : ℝ) ⊗ₜ[ℤ] ((-(m i)) • Additive.ofMul (E i))) =
      ∑ i, (d : ℝ) • ((-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)) :=
    Finset.sum_congr rfl (fun i _ => hTerm i)
  have hScale : (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F = (d : ℝ) • N := by
    change (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F =
      (d : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
    rw [hAdd,TensorProduct.tmul_add,TensorProduct.tmul_sum,hHead,hSum,smul_add,Finset.smul_sum]
  intro η
  let W : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)
  let f := ((classIntersectionForm k hdim).baseChange ℝ).flip W
  have hn : 0 ≤ f N := hN η
  have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd.le
  have hNonneg : 0 ≤ f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F) := by
    rw [hScale,map_smul]
    exact mul_nonneg hd' hn
  have hEval : f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F) =
      (classIntersectionNumber k X F (primeDivisorClass η) : ℝ) := by
    change ((classIntersectionForm k hdim).baseChange ℝ)
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul F)
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp [zsmul_eq_mul]
  rw [hEval] at hNonneg
  change 0 ≤ classIntersectionNumber k X F (primeDivisorClass η)
  exact_mod_cast hNonneg

end
end BiranII.JointOrdinary
