import EPIActualOriginalFirstProjectiveScalarEmbedding
import EPIActualCartesianClosedSectionPairKernel
import BiranIIOriginalFiniteSurfaceCenterOnOwnChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The original zero roster is transported by the already verified
native polynomial projective embedding e_A. Its actual scheme ideal
pulls back from the same projective zero centre. -/
namespace EPI.ActualOriginalFirstProjectiveZeroMarkTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualCartesianClosedSectionPairKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type w} (k : Type (max u w)) [Field k]
variable {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
  (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)

variable {ι : Type v} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

/-- It is the same original zero roster mark followed by the genuine
base-changed embedding, rather than a newly selected projective mark. -/
def nativeOriginalFirstProjectiveZeroMark (i : ι) : Spec (CommRingCat.of k) ⟶ (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) :=
  originalSurfaceZeroRosterMark π p hp i ≫ nativeOriginalFirstProjectiveScalarEmbedding k π e he

theorem actual_original_first_projective_zero_mark_fst (i : ι) :
    nativeOriginalFirstProjectiveZeroMark k π e he p hp i ≫ (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) = p i ≫ e := by
  change (originalSurfaceZeroRosterMark π p hp i ≫
    nativeOriginalFirstProjectiveScalarEmbedding k π e he) ≫ (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) = _
  rw [Category.assoc, actual_original_first_projective_embedding_fst k π e he, ← Category.assoc]
  have hm : originalSurfaceZeroRosterMark π p hp i ≫ pullback.fst π (originalParameterProjection k) = p i :=
    pullback.lift_fst _ _ _
  rw [hm]

theorem actual_original_first_projective_zero_mark_snd (i : ι) :
    nativeOriginalFirstProjectiveZeroMark k π e he p hp i ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) = (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))) := by
  change (originalSurfaceZeroRosterMark π p hp i ≫
    nativeOriginalFirstProjectiveScalarEmbedding k π e he) ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) = (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))))
  rw [Category.assoc, actual_original_first_projective_embedding_snd k π e he]
  exact pullback.lift_snd _ _ _

/-- Exact ideal of that very simultaneous mark in the polynomial
projective parameter family, as the sum of the two pulled ideals. -/
theorem actual_original_first_projective_zero_mark_kernel (i : ι) :
    (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker =
      (p i ≫ e).ker.comap (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) ⊔ (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))).ker.comap (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) := by
  have ha : (p i ≫ e) ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k)) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [Category.assoc, he, hp i]
  have hb : (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
      𝟙 (Spec (CommRingCat.of k)) := original_zero_parameter_over_base k
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : IsClosedImmersion (p i ≫ e) :=
    isClosedImmersion_of_comp_eq_id (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k)) (p i ≫ e) ha
  let _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))) :=
    isClosedImmersion_of_comp_eq_id (originalParameterProjection k) (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))) (original_zero_parameter_over_base k)
  exact actual_cartesian_closed_section_pair_kernel (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k))
    (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
    (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) (actual_native_polynomial_projective_scalar_cartesian σ k (Polynomial k))
    (p i ≫ e) (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))) ha hb (nativeOriginalFirstProjectiveZeroMark k π e he p hp i)
    (actual_original_first_projective_zero_mark_fst k π e he p hp i)
    (actual_original_first_projective_zero_mark_snd k π e he p hp i)

/-- Pull back the actual simultaneous zero mark kernel to the same
original Y×A¹. This is a literal equality of ideal sheaves. -/
theorem actual_original_first_zero_mark_kernel_pullback [IsClosedImmersion e] (i : ι) :
    (originalSurfaceZeroRosterMark π p hp i).ker =
      ((p i ≫ e).ker.comap (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) ⊔ (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))).ker.comap (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))).comap
        (nativeOriginalFirstProjectiveScalarEmbedding k π e he) := by
  let j : (pullback π (originalParameterProjection k)) ⟶ (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) := nativeOriginalFirstProjectiveScalarEmbedding k π e he
  let m : Spec (CommRingCat.of k) ⟶ (pullback π (originalParameterProjection k)) := originalSurfaceZeroRosterMark π p hp i
  let n : Spec (CommRingCat.of k) ⟶ (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) := nativeOriginalFirstProjectiveZeroMark k π e he p hp i
  let _ : IsClosedImmersion j := actual_original_first_projective_embedding_closed k π e he
  have hn : n ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) ≫ (originalParameterProjection k) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [← Category.assoc, actual_original_first_projective_zero_mark_snd k π e he p hp i]
    exact original_zero_parameter_over_base k
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : IsClosedImmersion n := isClosedImmersion_of_comp_eq_id ((Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) ≫ (originalParameterProjection k)) n hn
  have hm : m ≫ j = n := rfl
  have hC : IsPullback m (𝟙 (Spec (CommRingCat.of k))) j n :=
    IsPullback.of_vert_isIso_mono ⟨hm.trans (Category.id_comp n).symm⟩
  have hK : n.ker.comap j = m.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion n j,
      ← hC.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  change m.ker = ((p i ≫ e).ker.comap (nativePolynomialProjectiveScalarProjection σ k (Polynomial k)) ⊔ (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))).ker.comap (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))).comap j
  rw [← actual_original_first_projective_zero_mark_kernel k π e he p hp i]
  exact hK.symm

end
end EPI.ActualOriginalFirstProjectiveZeroMarkTransport
