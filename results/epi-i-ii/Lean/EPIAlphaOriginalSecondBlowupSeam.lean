import EPIAlphaOriginalSecondCenterIdeal
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! The actual whole next blowup of the already verified simultaneous
first marked family. Its old lift and exceptional seam are identified
scheme-theoretically with the original old surface and strict sextic. -/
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

private theorem equalIdeal_inclusion {S : Scheme.{u}} {I J : S.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg (fun D : S.IdealSheafData => D.subscheme) h)).hom ≫ J.subschemeι =
      I.subschemeι := by
  subst J
  exact Category.id_comp _

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

abbrev AlphaActualSecond (V : Cover Y s) (t : central e ⟶ Surface W) :=
  (alphaActualSecondCenter V t).blowup

abbrev alphaActualSecondProjection (V : Cover Y s) (t : central e ⟶ Surface W) :
    AlphaActualSecond V t ⟶ Surface W :=
  (alphaActualSecondCenter V t).blowupToBase

abbrev alphaActualSecondExceptionalIdeal (V : Cover Y s) (t : central e ⟶ Surface W) :
    (AlphaActualSecond V t).IdealSheafData :=
  (alphaActualSecondCenter V t).comap (alphaActualSecondProjection V t)

theorem alpha_actual_second_native_chart (U : (Surface W).affineOpens) :
    IsPullback (Proj.toSpecCoeff (reesAlgebra.grade ((alphaActualSecondCenter V t).ideal U)))
      ((alphaActualSecondCenter V t).blowupChart U.property)
      U.property.fromSpec (alphaActualSecondProjection V t) :=
  (alphaActualSecondCenter V t).isPullback_blowupChart_fromSpec U.property

theorem alpha_actual_second_exceptional_cartier :
    (alphaActualSecondExceptionalIdeal V t).IsEffectiveCartier :=
  (alphaActualSecondCenter V t).isEffectiveCartier_comap_blowupToBase

theorem alpha_actual_second_proper [IsLocallyNoetherian (Surface W)] :
    IsProper (alphaActualSecondProjection V t) := by
  change IsProper (alphaActualSecondCenter V t).blowupToBase
  infer_instance

variable [CharZero K] [IsAlgClosed K]

def alphaActualSecondOldLift (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    central e ⟶ AlphaActualSecond V t :=
  (alphaActualSecondCenter V t).blowupLift t
    (alpha_actual_second_center_comap_cartier a h)

theorem alpha_actual_old_lift_over_first (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    alphaActualSecondOldLift a h ≫ alphaActualSecondProjection V t = t :=
  (alphaActualSecondCenter V t).blowupLift_blowupToBase t _

theorem alpha_actual_old_lift_closed (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    IsClosedImmersion (alphaActualSecondOldLift a h) := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  exact (alphaActualSecondCenter V t).isClosedImmersion_blowupLift t
    (alpha_actual_second_center_comap_cartier a h)

theorem alpha_actual_second_seam_ideal (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (alphaActualSecondExceptionalIdeal V t).comap (alphaActualSecondOldLift a h) =
      FiberEquation.center V :=
  ((alphaActualSecondCenter V t).comap_blowupLift_comap_blowupToBase t
    (alpha_actual_second_center_comap_cartier a h)).trans
    (alpha_actual_second_center_comap_old h)

theorem alpha_actual_second_seam_is_original_curve (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    ∃ E : (FiberEquation.center V).subscheme ≅
      pullback (alphaActualSecondOldLift a h) (alphaActualSecondExceptionalIdeal V t).subschemeι,
      E.hom ≫ pullback.fst (alphaActualSecondOldLift a h)
        (alphaActualSecondExceptionalIdeal V t).subschemeι = (FiberEquation.center V).subschemeι := by
  let J := alphaActualSecondExceptionalIdeal V t
  let j := alphaActualSecondOldLift a h
  let D := FiberEquation.center V
  have hD : D = J.comap j := (alpha_actual_second_seam_ideal a h).symm
  let E₀ : D.subscheme ≅ (J.comap j).subscheme :=
    eqToIso (congrArg (fun I : (central e).IdealSheafData => I.subscheme) hD)
  let E := E₀ ≪≫ J.comapIso j
  refine ⟨E,?_⟩
  change (E₀.hom ≫ (J.comapIso j).hom) ≫ pullback.fst j J.subschemeι = D.subschemeι
  rw [Category.assoc, J.comapIso_hom_fst]
  exact equalIdeal_inclusion hD

end
end EPI.Incidence.Coble.ActualSecondGeometry
