import EPI.SeamMarkedPlaneInterpolation

/-! The closed centre on the affine chart as a single morphism from the split finite scheme. -/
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
def collected (W : Ten → Fin 2 → R) : SpecOf (Ten → R) ⟶ SpecOf (Polys R) :=
  Spec.map (CommRingCat.ofHom (readings W))

def marks (W : Ten → Fin 2 → R) : SpecOf (Ten → R) ⟶ Plane R :=
  collected W ≫ front R

def component (R : Type u) [CommRing R] (j : Ten) : SpecOf R ⟶ SpecOf (Ten → R) :=
  sectionOf (SpecOf R) j ≫ (affineIso 10 R).hom

theorem on_component (W : Ten → Fin 2 → R) (j : Ten) :
    component R j ≫ collected W = atMark (W j) := by
  rw [component,affine_restrict,collected,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem on_mark (W : Ten → Fin 2 → R) (j : Ten) :
    component R j ≫ marks W = markedPoint (W j) := by
  rw [marks,← Category.assoc,on_component,markedPoint]

theorem components_cover (z : SpecOf (Ten → R)) :
    ∃ j, ∃ x : SpecOf R, component R j x = z := by
  obtain ⟨j,x,t⟩ := Copies.cover ((affineIso 10 R).inv z)
  refine ⟨j,x,?_⟩
  rw [component,Scheme.Hom.comp_apply,t,← Scheme.Hom.comp_apply,Iso.inv_hom_id]
  rfl

theorem collected_closed (d : Separated W) : IsClosedImmersion (collected W) :=
  IsClosedImmersion.spec_of_surjective _ (all_values d)

end
end EPI.Incidence.Coble.ProjectiveMarks
