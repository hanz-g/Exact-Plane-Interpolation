import EPI.SeamHypersurfaceAffine

/-! A homogeneous equation gives a unique ideal sheaf in every relative dimension. -/
namespace EPI.Incidence.Coble.Hypersurface
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable {d : ℕ} {F : MvPolynomial (Fin (n+1)) R}
theorem affine_test (t : F.IsHomogeneous d) (Z : CommRingCat.{u})
    (a b : Spec Z ⟶ Aff R n) (h : a ≫ inclusion R i = b ≫ inclusion R k) :
    (localIdeal F i).comap a = (localIdeal F k).comap b := by
  have explain (e : Spec Z ⟶ Aff R n) :
      ∃ f : MvPolynomial (Fin n) R →+* Z, Spec.map (CommRingCat.ofHom f) = e :=
    ⟨(Spec.preimage e).hom, Spec.map_preimage e⟩
  obtain ⟨φ,rfl⟩ := explain a
  obtain ⟨ψ,rfl⟩ := explain b
  exact affine_agree t h

set_option backward.isDefEq.respectTransparency false in
theorem agree (t : F.IsHomogeneous d) {T : Scheme.{u}} (a b : T ⟶ Aff R n)
    (h : a ≫ inclusion R i = b ≫ inclusion R k) :
    (localIdeal F i).comap a = (localIdeal F k).comap b := by
  apply Scheme.IdealSheafData.ext_of_comap_openCover T.affineCover
  intro j
  rw [← comap_comp,← comap_comp]
  apply affine_test t _
  rw [Category.assoc,Category.assoc,h]

theorem existence (t : F.IsHomogeneous d) :
    ∃! I : (space R n).IdealSheafData, ∀ i : Fin (n+1),
      I.comap (inclusion R i) = localIdeal F i :=
  existsUnique_comap_eq_of_isOpenImmersion (inclusion R) (open_union R n)
    (localIdeal F) (fun _ _ {_} a b h => agree t a b h)

end
end EPI.Incidence.Coble.Hypersurface
