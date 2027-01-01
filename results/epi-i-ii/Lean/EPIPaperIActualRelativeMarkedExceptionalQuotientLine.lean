import EPIPaperIActualRelativeMarkedExceptionalWindow
import EPI.SeamExceptionalWeightResult
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf

/-! The actual relative exceptional line at one original marked section.
The affine Rees comparison is made on the same original marked window and
the resulting projective line lies over exactly the original Spec R. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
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

private abbrev A := LocalRing L
private abbrev J := radialIdeal L
private abbrev Q := A L ⧸ J L
private abbrev G (S : Type u) [CommRing S] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
private abbrev E₀ := affineBlowupExceptionalIdeal (J L)

def relativeMarkedExceptionalAffineArrow : projectiveLine (Q L) ⟶ Above L :=
  (affineBlowupExceptionalIsoProjectiveLine
    (actual_relative_marked_window_weakly_regular_pair L)
    (actual_relative_marked_window_pair_generates L)).inv ≫ (E₀ L).subschemeι

theorem actual_relative_marked_exceptional_affine_square :
    IsPullback (relativeMarkedExceptionalAffineArrow L)
      (projectiveLine (Q L) ↘ Spec (.of (Q L)))
      (contract (J L)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J L)))) :=
  isPullback_affineBlowupExceptionalIsoProjectiveLine
    (actual_relative_marked_window_weakly_regular_pair L)
    (actual_relative_marked_window_pair_generates L)

theorem actual_relative_marked_exceptional_own_window :
    (ExceptionalWeight.point W j).comap (upstairs d L) = E₀ L := by
  have : IsClosedImmersion (atMark (W j) ≫ front R) :=
    inferInstanceAs (IsClosedImmersion (markedPoint (W j)))
  have h : (markedPoint (W j)).ker.comap (around L) = sheaf (J L) := by
    rw [around,comap_comp,markedPoint,ProjectiveMarks.pull_kernel
      (atMark (W j)) (front R),point_formula,basic,pull_spec]
    rfl
  calc
    (ExceptionalWeight.point W j).comap (upstairs d L) =
        (sheaf (J L)).comap (contract (J L)) := by
      rw [ExceptionalWeight.point,← comap_comp,upstairs_down,comap_comp,h]
    _ = E₀ L := rfl

def relativeMarkedExceptionalAffineConormal :
    (Scheme.Modules.pullback (relativeMarkedExceptionalAffineArrow L)).obj (E₀ L).sheaf ≅
      Proj.twistingSheaf (G (Q L)) 1 :=
  (Scheme.Modules.pullback (relativeMarkedExceptionalAffineArrow L)).mapIso
    (affineBlowupExceptionalIdealIsoTwistingSheaf (A L) (J L)) ≪≫
  (Scheme.Modules.pullbackCongr
    (show relativeMarkedExceptionalAffineArrow L =
     (affineBlowupExceptionalIsoProjSymmetricAlgebra
       (actual_relative_marked_window_weakly_regular_pair L)
       (actual_relative_marked_window_pair_generates L)).inv ≫ (E₀ L).subschemeι by
        rw [relativeMarkedExceptionalAffineArrow,affineBlowupExceptionalIsoProjectiveLine_eq])).app _ ≪≫
  affineBlowupExceptionalProjSymmetricAlgebraPullbackTwistingSheafIso
    (actual_relative_marked_window_weakly_regular_pair L)
    (actual_relative_marked_window_pair_generates L) 1

def relativeMarkedExceptionalQuotientArrow : projectiveLine (Q L) ⟶ Surface W :=
  relativeMarkedExceptionalAffineArrow L ≫ upstairs d L

theorem actual_relative_marked_exceptional_quotient_square :
    IsPullback (relativeMarkedExceptionalQuotientArrow d L)
      (projectiveLine (Q L) ↘ Spec (.of (Q L))) (down W)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J L))) ≫ around L) :=
  (actual_relative_marked_exceptional_affine_square L).paste_horiz
    (upstairs_square d L).flip

def relativeMarkedExceptionalQuotientConormal :
    (Scheme.Modules.pullback (relativeMarkedExceptionalQuotientArrow d L)).obj
      (ExceptionalWeight.point W j).sheaf ≅ Proj.twistingSheaf (G (Q L)) 1 :=
  (ExceptionalWeight.point W j).pullbackCompComapSheafIso
    (upstairs d L) (relativeMarkedExceptionalAffineArrow L)
    (actual_relative_marked_exceptional_own_window d L) ≪≫
      relativeMarkedExceptionalAffineConormal L

end
end EPI.Incidence.Coble.RelativeExceptional
