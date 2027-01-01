import EPIPaperIActualRelativeMarkedExceptionalSubschemeIso

/-! Transfer the actual affine conormal through the same literal Q≃R
coefficient comparison and original global Rees window, and read it back
on the actual named exceptional subscheme. All earlier squares are native. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Marked hiding X
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j)
private abbrev G (S : Type u) [CommRing S] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)

def relativeMarkedExceptionalGroundConormal :
    (Scheme.Modules.pullback (relativeMarkedExceptionalGroundArrow d L)).obj
      (ExceptionalWeight.point W j).sheaf ≅ Proj.twistingSheaf (G R) 1 :=
  ((Scheme.Modules.pullbackComp (relativeMarkedExceptionalCoefficientArrow L)
    (relativeMarkedExceptionalQuotientArrow d L)).app
      (ExceptionalWeight.point W j).sheaf).symm ≪≫
    (Scheme.Modules.pullback (relativeMarkedExceptionalCoefficientArrow L)).mapIso
      (relativeMarkedExceptionalQuotientConormal d L) ≪≫
    nativeRelativeExceptionalCoefficientTwistingIso (relativeMarkedWindowQuotient L) 1

def relativeMarkedExceptionalSubschemeConormal :
    (Scheme.Modules.pullback ((relativeMarkedExceptionalSubschemeIso d L).hom ≫
      (ExceptionalWeight.point W j).subschemeι)).obj
      (ExceptionalWeight.point W j).sheaf ≅ Proj.twistingSheaf (G R) 1 :=
  (Scheme.Modules.pullbackCongr
    (actual_relative_marked_exceptional_subscheme_iso_ι d L)).app _ ≪≫
      relativeMarkedExceptionalGroundConormal d L

include d L in
theorem actual_relative_marked_exceptional_projective_line :
    ∃ e : projectiveLine R ≅ (ExceptionalWeight.point W j).subscheme,
      IsPullback (e.hom ≫ (ExceptionalWeight.point W j).subschemeι)
        (projectiveLine R ↘ Spec (.of R)) (down W) (markedPoint (W j)) ∧
      Nonempty ((Scheme.Modules.pullback
        (e.hom ≫ (ExceptionalWeight.point W j).subschemeι)).obj
          (ExceptionalWeight.point W j).sheaf ≅ Proj.twistingSheaf (G R) 1) :=
  ⟨relativeMarkedExceptionalSubschemeIso d L,
    actual_relative_marked_exceptional_subscheme_square d L,
    ⟨relativeMarkedExceptionalSubschemeConormal d L⟩⟩

end
end EPI.Incidence.Coble.RelativeExceptional
