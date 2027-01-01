import EPI.SeamMarkedPlaneCover

/-! The actual subscheme cut out by the ideal is ten copies of the base, with the specified section maps. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
def centreIso (d : Separated W) : SpecOf (Ten → R) ≅ (centre W).subscheme := by
  have : IsClosedImmersion (marks W) := marks_closed d
  let e := asIso (marks W).toImage
  exact e

theorem centreIso_over (d : Separated W) :
    (centreIso d).hom ≫ (centre W).subschemeι = marks W :=
  (marks W).toImage_imageι

def tenSections (d : Separated W) :
    total 10 (SpecOf R) ≅ (centre W).subscheme := affineIso 10 R ≪≫ centreIso d

theorem ten_over (d : Separated W) (j : Ten) :
    sectionOf (SpecOf R) j ≫ (tenSections d).hom ≫ (centre W).subschemeι =
      markedPoint (W j) := by
  rw [tenSections,Iso.trans_hom,Category.assoc,centreIso_over,← Category.assoc]
  exact on_mark W j

theorem reverse_over (d : Separated W) :
    (centre W).subschemeι = (centreIso d).inv ≫ marks W := by
  rw [← centreIso_over d,Iso.inv_hom_id_assoc]

theorem finite_etale (d : Separated W) :
    IsFinite ((centre W).subschemeι ≫ base R) ∧ Etale ((centre W).subschemeι ≫ base R) := by
  have := centre_finite W
  have := centre_etale W
  rw [reverse_over d,Category.assoc]
  exact ⟨inferInstance,inferInstance⟩

end
end EPI.Incidence.Coble.ProjectiveMarks
