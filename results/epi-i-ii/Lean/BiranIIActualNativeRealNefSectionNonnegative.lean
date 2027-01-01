import EPIPaperICommonNefSubtractPowers
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.CartierDivisor.Effectivity
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! Paper II, Lemma 4.4 and Corollary 4.7. On the actual integral locally factorial surface,
testing the genuine real Chow pairing on all prime divisors tests every line class having a
nonzero global section. This is the native effective Cartier to effective Weil divisor
decomposition, not a numerical effectivity hypothesis. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_real_nef_section_nonnegative
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (P : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (hN : ∀ η : CodimensionOnePoint X, 0 ≤
      (classIntersectionForm k hdim).baseChange ℝ P
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)))
    (L : LineBundleClass X)
    (hL : 0 < EPI.Incidence.Coble.GeometricNef.betti k L 0) :
      0 ≤ (classIntersectionForm k hdim).baseChange ℝ P
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul L) := by
  classical
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  obtain ⟨I,hI,hClass⟩ := EPI.Incidence.Coble.GeometricNef.represented k hL
  let T : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X := ofEffectiveCartier hI
  let D : SchemeWeilDivisor X := T.toWeilDivisor
  have hD : 0 ≤ D :=
    (isEffective_iff_toWeilDivisor_nonneg T).mp (isEffective_ofEffectiveCartier hI)
  have hClass' : weilToLineBundleClassHom X D = Additive.ofMul L := by
    change weilToLineBundleClassHom X T.toWeilDivisor = Additive.ofMul L
    rw [weilToLineBundleClassHom_toWeilDivisor]
    change Additive.ofMul (ofEffectiveCartier hI).toLineBundleClass = Additive.ofMul L
    rw [toLineBundleClass_ofEffectiveCartier,hClass,inv_inv]
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let F : Additive (LineBundleClass X) →+ ℝ :=
    (B P).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℝ (Additive (LineBundleClass X))) 1).toAddMonoidHom
  let g : SchemeWeilDivisor X →+ ℝ := F.comp (weilToLineBundleClassHom X)
  have hPrim (η : CodimensionOnePoint X) :
      0 ≤ F (Additive.ofMul (primeDivisorClass η)) :=
    hN η
  have hPart (η : CodimensionOnePoint X) :
      0 ≤ g (Finsupp.single η (D η)) := by
    change 0 ≤ F (weilToLineBundleClassHom X (Finsupp.single η (D η)))
    rw [weilToLineBundleClassHom_single,← primeDivisorClass_def,map_zsmul,zsmul_eq_mul]
    have hCoeff : 0 ≤ D η := WeilDivisor.coeff_nonneg hD η
    have hCoeffReal : (0 : ℝ) ≤ (D η : ℝ) := by exact_mod_cast hCoeff
    exact mul_nonneg hCoeffReal (hPrim η)
  have hsum : (∑ η ∈ D.support, Finsupp.single η (D η)) = D :=
    Finsupp.sum_single D
  have hg : 0 ≤ g D := by
    calc
      0 ≤ ∑ η ∈ D.support, g (Finsupp.single η (D η)) :=
        Finset.sum_nonneg (fun η _ => hPart η)
      _ = g D := by rw [← map_sum,hsum]
  change 0 ≤ F (weilToLineBundleClassHom X D) at hg
  rw [hClass'] at hg
  exact hg

end
end BiranII.JointOrdinary
