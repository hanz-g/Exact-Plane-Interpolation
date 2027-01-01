import EPIPaperISectionCurveChart

/-! Reading the homogeneous coefficient in a chart is ordinary dehomogenization. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance] MvPolynomial.gradedAlgebra
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open AlgebraicGeometry.Proj.twistingSheaf
open MvPolynomial
variable {n d : ℕ}

theorem read_fraction (i : Fin (n+1)) (F : graded R n d) :
    affineRead R i (fraction i F) = ProjCoordinates.dehom R i F := by
  rw [affineRead,fraction,HomogeneousLocalization.Away.lift_mk]
  have u : (ProjCoordinates.dehom_unit R i).unit = 1 := by
    apply Units.ext
    exact ProjCoordinates.dehom_pivot R i
  rw [u,one_pow,inv_one,Units.val_one,mul_one]
  rfl

abbrev parameter (i : Fin (n+1)) (φ : MvPolynomial (Fin n) R →+* S) :=
  ofRing (φ.comp (affineRead R i))

theorem parameter_over (i : Fin (n+1)) (φ : MvPolynomial (Fin n) R →+* S) :
    ofRing φ ≫ inclusion R i = parameter i φ ≫
      Proj.awayι (graded R n) (MvPolynomial.X i) (lin R i) one_pos := by
  rw [parameter,ofRing,ofRing,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rfl

end
end EPI.Incidence.Coble.SectionCurve
