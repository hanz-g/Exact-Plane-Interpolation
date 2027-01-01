import EPIPaperISectionCurveTwist
import EPIPaperISectionCurveScalar

/-! All degrees and all charts of projective space give the same scheme-theoretic equation, over arbitrary rings. -/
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

theorem all_tests (i : Fin (n+1)) (F : graded R n d) (φ : MvPolynomial (Fin n) R →+* S) :
    (ofRing φ ≫ inclusion R i).pullbackSections (twist R n d) ⊤ (form F) = 0 ↔
      φ (Hypersurface.equation F i) = 0 := by
  rw [parameter_over]
  let g := parameter i φ
  let f := Proj.awayι (graded R n) (MvPolynomial.X i) (lin R i) one_pos
  have k : ⊤ ≤ (g ≫ f) ⁻¹ᵁ patch (R:=R) i := by
    rw [Scheme.Hom.comp_preimage]
    have e : f ⁻¹ᵁ patch (R:=R) i = ⊤ :=
      top_unique (Proj.top_le_awayι_preimage_basicOpen (lin R i) one_pos)
    rw [e,g.preimage_top]
  rw [projection_test (g ≫ f) i k F,Proj.comp_awayι_appLE_awayToSection]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom
    (φ.comp (affineRead R i)))).appTop) (fraction i F) = 0 ↔ _
  rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
  let c := (Scheme.ΓSpecIso (.of S)).inv
  change c (φ (affineRead R i (fraction i F))) = 0 ↔ _
  rw [read_fraction]
  exact (iff_of_eq (congrArg (fun z => c (φ (Hypersurface.equation F i)) = z)
    (map_zero c.hom).symm)).trans (ConcreteCategory.bijective_of_isIso c).injective.eq_iff

end
end EPI.Incidence.Coble.SectionCurve
