import EPI.SeamProjProper

/-! Actual open immersions from affine space, over the coefficient ring. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (R : Type u) [CommRing R] (i : Fin (n+1))
theorem lin : X i ∈ graded R n 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)

def inclusion : Copies.SpecOf (MvPolynomial (Fin n) R) ⟶ space R n :=
  (Copies.specIso (chartIso R i).toRingEquiv).hom ≫
    Proj.awayι (graded R n) (X i) (lin R i) one_pos

instance open_inclusion : IsOpenImmersion (inclusion R i) := by
  unfold inclusion
  infer_instance

theorem inclusion_range :
    (inclusion R i).opensRange = Proj.basicOpen (graded R n) (X i) := by
  unfold inclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]

theorem inclusion_base : inclusion R i ≫ ground R n =
    Copies.projection R (MvPolynomial (Fin n) R) := by
  rw [inclusion,ground,Category.assoc,Proj.awayι_toSpecCoeff]
  change Spec.map (CommRingCat.ofHom (affineRead R i)) ≫ _ = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,
    show (affineRead R i).comp (algebraMap R (LocalizationAt R i)) = algebraMap R _ from
      RingHom.ext (read_scalar R i)]
  rfl

end
end EPI.Incidence.Coble.ProjCoordinates
