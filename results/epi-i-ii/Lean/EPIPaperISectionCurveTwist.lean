import EPIPaperISectionCurveChart

/-! The natural twisting sheaf, with the same underlying module as in the marked-plane jet calculation. -/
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

def Oplus (R : Type u) [CommRing R] (n d : ℕ) : InvertibleSheaf (space R n) := by
  refine ⟨twist R n d,Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (𝒜:=graded R n) (fun i : ULift.{u} (Fin (n+1)) => MvPolynomial.X i.down)
    (fun i => lin _ _) ?_ _⟩
  have r := ProjCoordinates.open_union R n
  simp only [ProjCoordinates.inclusion_range] at r
  exact top_unique (r.ge.trans (iSup_le (fun i => le_iSup
    (fun j : ULift.{u} (Fin (n+1)) => patch (R:=R) j.down) (ULift.up i))))

end
end EPI.Incidence.Coble.SectionCurve
