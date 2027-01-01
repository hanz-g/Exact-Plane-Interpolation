import EPI.SeamBlowCenterIdeals
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! Compare the ordinary Rees Proj over a ring with the relative blowup of its spectrum via the two universal properties. -/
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
abbrev Rees (I : Ideal R) : Scheme.{u} := Proj (grade I)

abbrev contract (I : Ideal R) : Rees I ⟶ SpecOf R := Proj.toSpecCoeff (grade I)

theorem rees_cartier : ((sheaf I).comap (contract I)).IsEffectiveCartier :=
  isEffectiveCartier_affineBlowupExceptionalIdeal I

theorem comparison_cartier : ((sheaf I).comap (sheaf I).blowupToBase).IsEffectiveCartier :=
  (sheaf I).isEffectiveCartier_comap_blowupToBase

def toRelative : Rees I ⟶ (sheaf I).blowup :=
  (sheaf I).blowupLift (contract I) (rees_cartier I)

def fromRelative : (sheaf I).blowup ⟶ Rees I :=
  projReesAlgebraLift I (sheaf I).blowupToBase (comparison_cartier I)

theorem relative_over : toRelative I ≫ (sheaf I).blowupToBase = contract I :=
  (sheaf I).blowupLift_blowupToBase _ _

theorem rees_over : fromRelative I ≫ contract I = (sheaf I).blowupToBase := by
  rw [contract,toSpecCoeff_reesAlgebra]
  exact projReesAlgebraLift_toSpecZero _ _

end
end EPI.Incidence.Coble.BlowCenter
