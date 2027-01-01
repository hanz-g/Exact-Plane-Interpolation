import EPI.SeamProjCover

/-! Normalized affine coordinates as an actual map from a test scheme to Proj. -/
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
variable [Algebra R S] (i : Fin (n+1)) (φ : MvPolynomial (Fin n) R →ₐ[R] S)
def homogeneousMap := (φ.comp (dehom R i)).toRingHom

def projective : Copies.SpecOf S ⟶ space R n :=
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ inclusion R i

theorem fixed : homogeneousMap i φ (X i) = 1 := by
  change φ (dehom R i (X i)) = 1
  rw [dehom_pivot,map_one]

theorem natural : φ.toRingHom.comp (affineRead R i) =
    Away.lift (graded R n) (homogeneousMap i φ)
      (show IsUnit (homogeneousMap i φ (X i)) by rw [fixed]; exact isUnit_one) := by
  have s := adjoin_range_awayXRatio (R:=R) i
  rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top] at s
  apply RingHom.ext
  intro z
  obtain ⟨P,rfl⟩ := s z
  have m := (homogeneousMap i φ).lift_comp_aeval_awayXRatio i (fixed i φ)
  exact (DFunLike.congr_fun (congrArg (φ.toRingHom.comp) (read_comp R i)) P).trans
    (DFunLike.congr_fun m P).symm

theorem mk_projective (h : IsUnit (homogeneousMap i φ (X i))) :
    projective i φ =
      Spec.map (CommRingCat.ofHom (Away.lift (graded R n) (homogeneousMap i φ) h)) ≫
        Proj.awayι (graded R n) (X i) (lin R i) one_pos := by
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (affineRead R i)) ≫ _ = _
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,natural]

end
end EPI.Incidence.Coble.ProjCoordinates
