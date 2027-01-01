import EPI.SeamMarkedPlaneUnion
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The union is a closed subscheme of the projective plane with exactly the stated support. -/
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
theorem range_marks (W : Ten → Fin 2 → R) :
    Set.range (marks W) = ⋃ j, Set.range (markedPoint (W j)) := by
  ext y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨j,x,rfl⟩ := components_cover z
    refine ⟨j,x,?_⟩
    rw [← Scheme.Hom.comp_apply,on_mark]
  rintro ⟨j,x,rfl⟩
  exact ⟨component R j x,by rw [← Scheme.Hom.comp_apply,on_mark]⟩

theorem marks_closed (d : Separated W) : IsClosedImmersion (marks W) := by
  have := collected_closed d
  have : IsPreimmersion (marks W) := by unfold marks;infer_instance
  apply IsClosedImmersion.of_isPreimmersion
  rw [range_marks]
  exact isClosed_iUnion_of_finite fun j => (markedPoint (W j)).isClosedEmbedding.isClosed_range

def centre (W : Ten → Fin 2 → R) : (Plane R).IdealSheafData := (marks W).ker

theorem support (d : Separated W) :
    ↑(centre W).support = ⋃ j, Set.range (markedPoint (W j)) := by
  have := marks_closed d
  rw [centre,Scheme.Hom.support_ker,(marks W).isClosedEmbedding.isClosed_range.closure_eq,
    range_marks]

end
end EPI.Incidence.Coble.ProjectiveMarks
