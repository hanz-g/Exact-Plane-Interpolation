import EPI.SeamMovingFormResult
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Restriction

/-! Direct images on affine schemes as ideal contractions and the open of a principal equation. -/
namespace EPI.Incidence.Coble.Saturation
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {a b : R} {n : ℕ}
theorem push (φ : R →+* S) (I : Ideal S) :
    (sheaf I).map (Spec.map (CommRingCat.ofHom φ)) = sheaf (I.comap φ) := by
  have ker {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
      (Spec.map (CommRingCat.ofHom f)).ker = sheaf (RingHom.ker f) :=
    Scheme.Hom.ker_Spec_map _
  have q := ker (Ideal.Quotient.mk I)
  rw [Ideal.mk_ker] at q
  rw [← q,← Scheme.Hom.ker_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,ker,
    ← RingHom.comap_ker,Ideal.mk_ker]

theorem open_spec (a : R) :
    (principal a).support.compl = PrimeSpectrum.basicOpen a := by
  have t : ((principal a).support : Set (SpecOf R)) =
      PrimeSpectrum.zeroLocus (Ideal.span {a} : Ideal R) := by
    rw [principal,BlowCenter.sheaf,coe_support_ofIdealTop,Spec_zeroLocus,← Ideal.coe_comap,
      Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]
  ext p
  change p ∉ ((principal a).support : Set (SpecOf R)) ↔ _
  rw [t,PrimeSpectrum.zeroLocus_span]
  exact not_congr Set.singleton_subset_iff

end
end EPI.Incidence.Coble.Saturation
