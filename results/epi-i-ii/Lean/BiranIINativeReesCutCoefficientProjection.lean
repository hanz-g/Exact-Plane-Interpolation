import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Same native Rees projection on a coefficient cut. Only the actual
coefficient map is needed for the commuting equation; re-instantiating
the full dependent Cartesian square is unnecessary here. -/
namespace BiranII.NativeReesCutCoefficientProjection
open AlgebraicGeometry CategoryTheory reesAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem native_rees_cut_projection_over_coefficient
    {B B₀ : Type u} [CommRing B] [CommRing B₀]
    (f : B →+* B₀) (J : Ideal B) (Gr : grade J →+*ᵍ grade (J.map f))
    (hi : HomogeneousIdeal.irrelevant (grade (J.map f)) ≤
      (HomogeneousIdeal.irrelevant (grade J)).map Gr)
    (hCoeff : ∀ b : B, Gr.toRingHom (algebraMap B (reesAlgebra J) b) =
      algebraMap B₀ (reesAlgebra (J.map f)) (f b)) :
    Proj.map Gr hi ≫ Proj.toSpecCoeff (R := B) (grade J) =
      Proj.toSpecCoeff (R := B₀) (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, Proj.toSpecCoeff_def]
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  apply Subtype.ext
  simpa only [CommRingCat.hom_ofHom, GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
    RingHom.comp_apply, GradedRingHom.coe_toRingHom] using hCoeff b

end
end BiranII.NativeReesCutCoefficientProjection
