import EPI.SeamPlaneBaseComponents

/-! The ordered ten point scheme and the full centre ideal commute with arbitrary base change. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
open EPI.Incidence.Coble.ProjectiveMarks
variable {W : Ten → Fin 2 → R} {j k : Ten}
set_option backward.isDefEq.respectTransparency false in
theorem total_square (W : Ten → Fin 2 → R) :
    IsPullback (transport σ) (marks (change σ W) ≫ ProjectiveMarks.base S)
      (marks W ≫ ProjectiveMarks.base R) (ofRing σ) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (components R) fun j => ?_
  exact via_chart (section_square σ j) (label_square σ W j)

theorem marks_square (W : Ten → Fin 2 → R) :
    IsPullback (marks (change σ W)) (transport σ) (project σ 2) (marks W) :=
  (total_square σ W).flip.of_right (on_marks σ W) (projective_square σ 2).flip

theorem pull_ideal {A B X Y : Scheme.{u}} {i : A ⟶ X} {g : A ⟶ B} {h : X ⟶ Y} {j : B ⟶ Y}
    (s : IsPullback i g h j) [IsClosedImmersion j] : i.ker = j.ker.comap h := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso s.isoPullback.hom,s.isoPullback_hom_fst]

theorem center_change (d : Separated W) :
    centre (change σ W) = (centre W).comap (project σ 2) := by
  have := marks_closed d
  exact pull_ideal (marks_square σ W)

theorem support_change (d : Separated W) :
    outside (change σ W) = project σ 2 ⁻¹ᵁ outside W := by
  rw [outside,center_change σ d,Scheme.IdealSheafData.support_comap]
  rfl

end
end EPI.Incidence.Coble.PlaneBase
