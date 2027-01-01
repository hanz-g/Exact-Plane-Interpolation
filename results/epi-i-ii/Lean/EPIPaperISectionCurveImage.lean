import EPIPaperISectionCurveEquation

/-! The projective equation as a genuine zero ideal. There are no residual components supported at infinity. -/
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

theorem zero_ideal (F : graded R n d) :
    (Oplus R n d).zeroIdealSheaf (form F) =
      Hypersurface.ideal ((MvPolynomial.mem_homogeneousSubmodule d F.val).mp F.property) := by
  apply Hypersurface.unique (F:=F.val) (n:=n) (d:=d)
  intro i
  exact chart_test (Oplus R n d) (form F) (inclusion R i) (Hypersurface.equation F i) (all_tests i F)

theorem total_ideal (F : graded R n d) (g : Y ⟶ space R n) :
    ((InvertibleSheaf.pullback g).obj (Oplus R n d)).zeroIdealSheaf
      (g.pullbackSections (twist R n d) ⊤ (form F)) =
      (Hypersurface.ideal ((MvPolynomial.mem_homogeneousSubmodule d F.val).mp F.property)).comap g := by
  rw [← zero_ideal F]
  exact (Oplus R n d).zeroIdealSheaf_pullbackSections g (form F)

end
end EPI.Incidence.Coble.SectionCurve
