import EPI.SeamRelativeCurveLocal

/-! A flat ring quotient with one regular equation defines a relative effective Cartier ideal on Spec. -/
namespace EPI.Incidence.Coble.RelativeCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
theorem quotient_ker (I : Ideal A) :
    sheaf I = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker := by
  rw [Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,Ideal.mk_ker]
  rfl

theorem quotient_over (R : Type u) [CommRing R] [Algebra R A] (I : Ideal A) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Copies.projection R A =
      Copies.projection R (A ⧸ I) := by
  rw [Copies.projection,Copies.projection,← Spec.map_comp,← CommRingCat.ofHom_comp]

theorem flat_quotient (R : Type u) [CommRing R] [Algebra R A] (I : Ideal A)
    (t : Module.Flat R (A ⧸ I)) :
    Flat ((sheaf I).subschemeι ≫ Copies.projection R A) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  apply via_quotient _ _ (quotient_ker I)
  rw [quotient_over,Copies.projection,Flat.SpecMap_iff,CommRingCat.hom_ofHom]
  exact RingHom.flat_algebraMap_iff.mpr t

theorem relative (R : Type u) [CommRing R] [Algebra R A] {a : A} (t : IsSMulRegular A a)
    (v : Module.Flat R (A ⧸ Ideal.span {a})) :
    (principal a).IsRelativeEffectiveCartier (Copies.projection R A) := by
  refine ⟨?_,flat_quotient R _ v⟩
  rw [principal,BlowCenter.sheaf,Ideal.map_span,Set.image_singleton]
  exact isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv t

end
end EPI.Incidence.Coble.RelativeCurve
