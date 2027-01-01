import EPIPaperIActualNativeRelativeExceptionalCoefficientProjectiveLine
import EPIPaperIActualRelativeMarkedExceptionalQuotientLine

/-! The coefficient-square comparison is specialized to the literal
original marked window quotient, then pasted to the actual global blowup.
The resulting projective line is exactly the scheme of the same original
individual exceptional ideal, not the union or a reselected mark. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Marked hiding X
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j)
private abbrev Q := LocalRing L ⧸ radialIdeal L

def relativeMarkedExceptionalCoefficientArrow : projectiveLine R ⟶ projectiveLine (Q L) :=
  nativeRelativeExceptionalCoefficientArrow (relativeMarkedWindowQuotient L)

theorem actual_relative_marked_exceptional_coefficient_square :
    IsPullback (relativeMarkedExceptionalCoefficientArrow L)
      (projectiveLine R ↘ Spec (.of R))
      (projectiveLine (Q L) ↘ Spec (.of (Q L)))
      (Spec.map (CommRingCat.ofHom (relativeMarkedWindowQuotient L).toRingHom)) :=
  actual_native_relative_exceptional_coefficient_square (relativeMarkedWindowQuotient L)

def relativeMarkedExceptionalGroundArrow : projectiveLine R ⟶ Surface W :=
  relativeMarkedExceptionalCoefficientArrow L ≫ relativeMarkedExceptionalQuotientArrow d L

theorem actual_relative_marked_exceptional_ground_square :
    IsPullback (relativeMarkedExceptionalGroundArrow d L)
      (projectiveLine R ↘ Spec (.of R)) (down W) (markedPoint (W j)) := by
  have h : IsPullback (relativeMarkedExceptionalGroundArrow d L)
      (projectiveLine R ↘ Spec (.of R)) (down W)
      (Spec.map (CommRingCat.ofHom (relativeMarkedWindowQuotient L).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (radialIdeal L))) ≫ around L) :=
    (actual_relative_marked_exceptional_coefficient_square L).paste_horiz
      (actual_relative_marked_exceptional_quotient_square d L)
  exact (actual_relative_marked_window_quotient_mark L) ▸ h

theorem actual_relative_marked_exceptional_ground_closed :
    IsClosedImmersion (relativeMarkedExceptionalGroundArrow d L) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (actual_relative_marked_exceptional_ground_square d L).flip inferInstance

theorem actual_relative_marked_exceptional_ground_ker :
    (ExceptionalWeight.point W j).subschemeι.ker =
      (relativeMarkedExceptionalGroundArrow d L).ker :=
  (ExceptionalWeight.point W j).ker_subschemeι.trans
    (ker_eq_comap_of_isPullback _ (actual_relative_marked_exceptional_ground_square d L)).symm

def relativeMarkedExceptionalSubschemeIso :
    projectiveLine R ≅ (ExceptionalWeight.point W j).subscheme := by
  let E := ExceptionalWeight.point W j
  let i := relativeMarkedExceptionalGroundArrow d L
  let _ : IsClosedImmersion i := actual_relative_marked_exceptional_ground_closed d L
  have h : E.subschemeι.ker = i.ker := actual_relative_marked_exceptional_ground_ker d L
  have := IsClosedImmersion.isIso_lift E.subschemeι i h
  exact asIso (IsClosedImmersion.lift E.subschemeι i h.le)

theorem actual_relative_marked_exceptional_subscheme_iso_ι :
    (relativeMarkedExceptionalSubschemeIso d L).hom ≫ (ExceptionalWeight.point W j).subschemeι =
      relativeMarkedExceptionalGroundArrow d L :=
  IsClosedImmersion.lift_fac _ _ _

theorem actual_relative_marked_exceptional_subscheme_square :
    IsPullback ((relativeMarkedExceptionalSubschemeIso d L).hom ≫
      (ExceptionalWeight.point W j).subschemeι)
      (projectiveLine R ↘ Spec (.of R)) (down W) (markedPoint (W j)) :=
  (actual_relative_marked_exceptional_subscheme_iso_ι d L).symm ▸
    actual_relative_marked_exceptional_ground_square d L

end
end EPI.Incidence.Coble.RelativeExceptional
