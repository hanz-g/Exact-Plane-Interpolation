import EPIAlphaOriginalSecondSeamProjectiveLine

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
open EPI.Incidence.Coble.ProjCoordinates

theorem alpha_actual_same_family_second_seam
    (a : FiberEquation.Complete V W) (r : CurveField.Rational V) :
    ∃ t₀ : central e ⟶ Surface W,
      ∃ h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t₀,
        ∃ F : pullback (alphaActualSecondOldLift a h)
          (alphaActualSecondExceptionalIdeal V t₀).subschemeι ≅ ProjCoordinates.space K 1,
          alphaActualSecondOldLift a h ≫ alphaActualSecondProjection V t₀ = t₀ ∧
          IsClosedImmersion (alphaActualSecondOldLift a h) ∧
          (alphaActualSecondExceptionalIdeal V t₀).comap (alphaActualSecondOldLift a h) =
            FiberEquation.center V ∧
          F.hom ≫ ProjCoordinates.ground K 1 =
            pullback.fst (alphaActualSecondOldLift a h)
              (alphaActualSecondExceptionalIdeal V t₀).subschemeι ≫ family (specialList e) := by
  obtain ⟨t₀,h,_⟩ := a.central.comparison
  obtain ⟨F,hF⟩ := alpha_actual_second_seam_projective_line a h r
  exact ⟨t₀,h,F,alpha_actual_old_lift_over_first a h,alpha_actual_old_lift_closed a h,
    alpha_actual_second_seam_ideal a h,hF⟩
end
end EPI.Incidence.Coble.ActualSecondGeometry
