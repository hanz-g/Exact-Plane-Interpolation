import EPI.SeamBlowCenterComparison

/-! The comparison maps are inverse over the affine base. -/
namespace EPI.Incidence.Coble.BlowCenter
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {X Y Z : Scheme.{u}} {j k : Ten}
open TauCeti.AlgebraicGeometry reesAlgebra
variable (I : Ideal R)
theorem rees_left : toRelative I ≫ fromRelative I = 𝟙 _ := by
  trans projReesAlgebraLift I (contract I) (rees_cartier I)
  · apply eq_projReesAlgebraLift
    rw [← toSpecCoeff_reesAlgebra,Category.assoc]
    change toRelative I ≫ fromRelative I ≫ contract I = contract I
    rw [rees_over,relative_over]
  exact projReesAlgebraLift_eq_id (I:=I)

theorem rees_right : fromRelative I ≫ toRelative I = 𝟙 _ := by
  trans (sheaf I).blowupLift _ (comparison_cartier I)
  · apply eq_blowupLift
    rw [Category.assoc,relative_over,rees_over]
  exact ((sheaf I).eq_blowupLift (comparison_cartier I) (Category.id_comp _)).symm

def reesIso : Rees I ≅ (sheaf I).blowup where
  hom := toRelative I
  inv := fromRelative I
  hom_inv_id := rees_left I
  inv_hom_id := rees_right I

theorem rees_square :
    IsPullback (contract I) (reesIso I).hom (𝟙 (SpecOf R)) (sheaf I).blowupToBase :=
  IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (relative_over I).symm⟩

end
end EPI.Incidence.Coble.BlowCenter
