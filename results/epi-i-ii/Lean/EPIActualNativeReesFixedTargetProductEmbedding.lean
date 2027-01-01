import EPIActualNativeAffineReesProjectiveEmbedding
import EPIActualPolynomialProjectiveBaseChange

/-! A native affine Rees embedding over its own coefficient ring has
the same fixed projective coordinate map over a smaller coefficient
ring. The actual relative target is the Cartesian product with that
fixed Proj, and the canonical closed immersion has both specified legs. -/
namespace EPI.ActualNativeReesFixedTargetProductEmbedding
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeReesHomogeneousCoordinates BiranII.NativeReesProjectiveScalarStructure
open EPI.ActualNativeAffineReesProjectiveEmbedding EPI.ActualPolynomialProjectiveBaseChange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} {R S : Type (max u w)} [CommRing R] [CommRing S] [Algebra R S]
variable (J : Ideal S) (x : σ → S) (hx : ∀ j, x j ∈ J)

private theorem native_rees_fixed_target_graded_factor :
    (nativeReesHomogeneousCoordinates (RingHom.id S) J x hx).comp
        (nativePolynomialProjectiveScalarGradedMap σ R S) =
      nativeReesHomogeneousCoordinates (algebraMap R S) J x hx := by
  apply GradedRingHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    change nativeReesHomogeneousCoordinates (RingHom.id S) J x hx
        (MvPolynomial.map (algebraMap R S) (MvPolynomial.C r)) =
      nativeReesHomogeneousCoordinates (algebraMap R S) J x hx (MvPolynomial.C r)
    simp only [MvPolynomial.map_C, native_rees_homogeneous_coordinates_C, RingHom.id_apply]
  · intro i
    change nativeReesHomogeneousCoordinates (RingHom.id S) J x hx
        (MvPolynomial.map (algebraMap R S) (MvPolynomial.X i)) =
      nativeReesHomogeneousCoordinates (algebraMap R S) J x hx (MvPolynomial.X i)
    rw [MvPolynomial.map_X, native_rees_homogeneous_coordinates_X,
      native_rees_homogeneous_coordinates_X]

/-- The actual fixed target coordinate arrow is the coefficient
projection of the closed affine Rees coordinate embedding. -/
theorem actual_native_rees_fixed_target_projective_factor
    (hJ : Ideal.span (Set.range x) = J) :
    nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ ≫
        nativePolynomialProjectiveScalarProjection σ R S =
      nativeReesProjectiveCoordinates (algebraMap R S) J x hx hJ := by
  unfold nativeReesProjectiveCoordinates nativePolynomialProjectiveScalarProjection
  rw [← Proj.map_comp]
  exact Proj.map_congr (native_rees_fixed_target_graded_factor (R := R) J x hx) _ _

/-- Actual native relative closed embedding into the fixed-target
Cartesian product, not an independently selected projective space. -/
def nativeReesFixedTargetProductEmbedding
    (hJ : Ideal.span (Set.range x) = J) :
    Proj (reesAlgebra.grade J) ⟶ pullback
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ ≫
    (actual_native_polynomial_projective_scalar_cartesian σ R S).isoPullback.hom

theorem actual_native_rees_fixed_target_product_embedding
    (hJ : Ideal.span (Set.range x) = J) :
    IsClosedImmersion (nativeReesFixedTargetProductEmbedding (R := R) J x hx hJ) ∧
      nativeReesFixedTargetProductEmbedding (R := R) J x hx hJ ≫
        pullback.fst (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
        nativeReesProjectiveCoordinates (algebraMap R S) J x hx hJ ∧
      nativeReesFixedTargetProductEmbedding (R := R) J x hx hJ ≫
        pullback.snd (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
        Proj.toSpecCoeff (reesAlgebra.grade J) := by
  have h := actual_native_rees_projective_embedding J x hx hJ
  let _ : IsClosedImmersion (nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ) := h.1
  let c := actual_native_polynomial_projective_scalar_cartesian σ R S
  refine ⟨?_,?_,?_⟩
  · change IsClosedImmersion
      (nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ ≫ c.isoPullback.hom)
    infer_instance
  · unfold nativeReesFixedTargetProductEmbedding
    rw [Category.assoc, IsPullback.isoPullback_hom_fst]
    exact actual_native_rees_fixed_target_projective_factor (R := R) J x hx hJ
  · unfold nativeReesFixedTargetProductEmbedding
    rw [Category.assoc, IsPullback.isoPullback_hom_snd]
    exact h.2

end
end EPI.ActualNativeReesFixedTargetProductEmbedding
