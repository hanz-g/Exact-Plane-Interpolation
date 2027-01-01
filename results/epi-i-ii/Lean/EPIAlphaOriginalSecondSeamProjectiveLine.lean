import EPIAlphaOriginalSecondBlowupSeam
import EPI.SeamCurveFieldProjective

/-! The scheme-theoretic actual seam in the second blowup of the
initial simultaneous arc, over the exact old residue field, is the
same normalized rational center proved by Alpha. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.RadialChart
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]
variable {t : central e ⟶ Surface W}
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.ProjCoordinates

theorem alpha_actual_second_seam_projective_line
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hR : CurveField.Rational V) :
    ∃ F : pullback (alphaActualSecondOldLift a h)
        (alphaActualSecondExceptionalIdeal V t).subschemeι ≅ ProjCoordinates.space K 1,
      F.hom ≫ ProjCoordinates.ground K 1 =
        pullback.fst (alphaActualSecondOldLift a h)
          (alphaActualSecondExceptionalIdeal V t).subschemeι ≫ family (specialList e) := by
  obtain ⟨E,hE⟩ := alpha_actual_second_seam_is_original_curve a h
  obtain ⟨R,hR₀⟩ := hR
  let j := alphaActualSecondOldLift a h
  let I := alphaActualSecondExceptionalIdeal V t
  have hB : E.hom ≫ pullback.fst j I.subschemeι ≫ family (specialList e) = centerMap V := by
    rw [← Category.assoc,hE,centerMap]
  refine ⟨E.symm ≪≫ R,?_⟩
  change (E.inv ≫ R.hom) ≫ ProjCoordinates.ground K 1 = _
  rw [Category.assoc,hR₀,← hB,← Category.assoc,E.inv_hom_id,Category.id_comp]

end
end EPI.Incidence.Coble.ActualSecondGeometry
