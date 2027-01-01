import EPIAlphaOriginalSecondBlowupSeam
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic

/-! The old embedding just constructed really is the native schematic
strict transform, with its inclusion and projection maps intact. -/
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

theorem alpha_actual_second_old_strict_transform
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    ∃ E : ((alphaActualSecondCenter V t).blowupMap t).ker.subscheme ≅ central e,
      E.inv ≫ ((alphaActualSecondCenter V t).blowupMap t).ker.subschemeι =
        alphaActualSecondOldLift a h ∧
      E.hom ≫ t = ((alphaActualSecondCenter V t).blowupMap t).ker.subschemeι ≫
        alphaActualSecondProjection V t := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let J := alphaActualSecondCenter V t
  have hJ : (J.comap t).IsEffectiveCartier := alpha_actual_second_center_comap_cartier a h
  exact ⟨J.blowupStrictTransformIso t hJ,
    J.blowupStrictTransformIso_inv_subschemeι t hJ,
    J.blowupStrictTransformIso_hom_comp t hJ⟩

theorem alpha_actual_second_old_strict_ideal
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (alphaActualSecondOldLift a h).ker = ((alphaActualSecondCenter V t).blowupMap t).ker :=
  (alphaActualSecondCenter V t).ker_blowupLift t
    (alpha_actual_second_center_comap_cartier a h)

end
end EPI.Incidence.Coble.ActualSecondGeometry
