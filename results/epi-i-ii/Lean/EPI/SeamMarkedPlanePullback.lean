import EPI.SeamMarkedPlaneCentre

/-! Identify the restricted ideal on the entire affine chart, before taking radicals. -/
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
theorem pull_kernel {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    [Mono f] [IsClosedImmersion (g ≫ f)] :
    (g ≫ f).ker.comap f = g.ker := by
  have h : IsPullback g (𝟙 X) f (g ≫ f) := IsPullback.of_vert_isIso_mono ⟨by simp⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom,h.isoPullback_hom_fst]

theorem on_front (d : Separated W) :
    (centre W).comap (front R) = (collected W).ker := by
  have : IsClosedImmersion (collected W ≫ front R) := marks_closed d
  exact pull_kernel _ _

def coordinates (I : (SpecOf R).IdealSheafData) : Ideal R :=
  (Scheme.IdealSheafData.equivOfIsAffine I).comap (Scheme.ΓSpecIso (.of R)).inv.hom

set_option backward.isDefEq.respectTransparency false in
theorem coordinates_ker (σ : R →+* S) :
    coordinates (Spec.map (CommRingCat.ofHom σ)).ker = RingHom.ker σ := by
  rw [coordinates, Scheme.ker_of_isAffine,← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    OrderRingIso.apply_symm_apply,RingHom.comap_ker,← CommRingCat.hom_comp,
    ← Scheme.ΓSpecIso_inv_naturality,CommRingCat.hom_comp]
  exact RingHom.ker_equiv_comp σ (Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv

theorem all_equations (d : Separated W) :
    coordinates ((centre W).comap (front R)) = RingHom.ker (readings W) := by
  rw [on_front d,collected,coordinates_ker]

end
end EPI.Incidence.Coble.ProjectiveMarks
