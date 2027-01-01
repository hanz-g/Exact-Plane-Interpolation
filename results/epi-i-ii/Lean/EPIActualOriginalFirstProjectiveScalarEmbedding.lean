import EPIActualPolynomialProjectiveBaseChange
import BiranIIOriginalSurfaceAffineZeroMark
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The actual original product Y × A¹ embeds in the polynomial Proj
by base change of the fixed original e:Y→Proj. This module isolates
that actual construction from the marked ideal transport consumer. -/
namespace EPI.ActualOriginalFirstProjectiveZeroMarkTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark
open EPI.ActualPolynomialProjectiveBaseChange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type w} (k : Type (max u w)) [Field k]
variable {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))

private theorem nativeOriginalFirstProjectiveScalarEmbedding_condition
    (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π) :
    (pullback.fst π (originalParameterProjection k) ≫ e) ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k)) =
      pullback.snd π (originalParameterProjection k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [Category.assoc, he]
  exact pullback.condition

/-- The actual induced projective closed embedding over the original
parameter line, retaining the old product scheme without replacement. -/
def nativeOriginalFirstProjectiveScalarEmbedding
    (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π) : (pullback π (originalParameterProjection k)) ⟶ (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) :=
  (actual_native_polynomial_projective_scalar_cartesian σ k (Polynomial k)).lift
    (pullback.fst π (originalParameterProjection k) ≫ e) (pullback.snd π (originalParameterProjection k))
    (nativeOriginalFirstProjectiveScalarEmbedding_condition k π e he)

variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)

theorem actual_original_first_projective_embedding_fst :
    nativeOriginalFirstProjectiveScalarEmbedding k π e he ≫ (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) =
      pullback.fst π (originalParameterProjection k) ≫ e :=
  (actual_native_polynomial_projective_scalar_cartesian σ k (Polynomial k)).lift_fst
    (pullback.fst π (originalParameterProjection k) ≫ e) (pullback.snd π (originalParameterProjection k)) _

theorem actual_original_first_projective_embedding_snd :
    nativeOriginalFirstProjectiveScalarEmbedding k π e he ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) =
      pullback.snd π (originalParameterProjection k) :=
  (actual_native_polynomial_projective_scalar_cartesian σ k (Polynomial k)).lift_snd
    (pullback.fst π (originalParameterProjection k) ≫ e) (pullback.snd π (originalParameterProjection k)) _

theorem actual_original_first_projective_embedding_cartesian :
    IsPullback (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
      (pullback.fst π (originalParameterProjection k)) (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) e := by
  let a : (pullback π (originalParameterProjection k)) ⟶ (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) := nativeOriginalFirstProjectiveScalarEmbedding k π e he
  have hs : a ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) = pullback.snd π (originalParameterProjection k) :=
    actual_original_first_projective_embedding_snd k π e he
  have hf : a ≫ (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) = pullback.fst π (originalParameterProjection k) ≫ e :=
    actual_original_first_projective_embedding_fst k π e he
  have ho : IsPullback (a ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))) (pullback.fst π (originalParameterProjection k)) (originalParameterProjection k) (e ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k))) := by
    rw [hs, he]
    exact (IsPullback.of_hasPullback π (originalParameterProjection k)).flip
  exact ho.of_right hf (actual_native_polynomial_projective_scalar_cartesian σ k (Polynomial k)).flip

theorem actual_original_first_projective_embedding_closed [IsClosedImmersion e] :
    IsClosedImmersion (nativeOriginalFirstProjectiveScalarEmbedding k π e he) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (actual_original_first_projective_embedding_cartesian k π e he).flip inferInstance

end
end EPI.ActualOriginalFirstProjectiveZeroMarkTransport
