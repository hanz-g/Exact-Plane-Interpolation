import EPIAlphaOriginalSecondTotalCoefficientProduct
import EPIAlphaOriginalSecondOldStrictTransform
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Restriction

/-! The original coefficient-zero subscheme of the actual same
second blowup is the scheme-theoretic union of the old strict lift
and the exceptional divisor, each appearing with multiplicity one.
The old native strict-transform theorem is applied to t.ker via the
canonical closed-image isomorphism, not a different old surface. -/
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

theorem alpha_actual_second_old_exceptional_inf_eq_product
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (alphaActualSecondOldLift a h).ker ⊓ alphaActualSecondExceptionalIdeal V t =
      (alphaActualSecondOldLift a h).ker * alphaActualSecondExceptionalIdeal V t := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let J := alphaActualSecondCenter V t
  let i := alphaActualSecondOldLift a h
  let k := t.ker.subschemeι
  let e₀ := t.toImage
  let _ : IsIso e₀ := inferInstance
  have he : e₀ ≫ k = t := t.toImage_imageι
  have hi : inv e₀ ≫ t = k :=
    (congrArg (fun z => inv e₀ ≫ z) he.symm).trans (IsIso.inv_hom_id_assoc e₀ k)
  have hc : (J.comap k).IsEffectiveCartier := by
    have H := (alpha_actual_second_center_comap_cartier a h).comap (inv e₀)
    rwa [← comap_comp,hi] at H
  let j₀ := J.blowupLift k hc
  have hj : e₀ ≫ j₀ = i := by
    apply J.eq_blowupLift (alpha_actual_second_center_comap_cartier a h)
    rw [Category.assoc,J.blowupLift_blowupToBase,he]
  have hk : i.ker = (J.blowupMap k).ker :=
    (congrArg (fun f => f.ker) hj.symm).trans
      ((Scheme.Hom.ker_comp_of_isIso e₀ j₀).trans (J.ker_blowupLift k hc))
  change i.ker ⊓ J.comap J.blowupToBase = i.ker * J.comap J.blowupToBase
  rw [hk]
  exact J.ker_blowupMap_subschemeι_inf_comap_blowupToBase t.ker

theorem alpha_actual_second_central_union
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    [Flat (family W)] :
    (alphaActualSecondOldLift a h).ker ⊓ alphaActualSecondExceptionalIdeal V t =
      t.ker.comap (alphaActualSecondProjection V t) :=
  (alpha_actual_second_old_exceptional_inf_eq_product a h).trans
    (alpha_actual_second_total_coefficient_ideal_product a h)

end
end EPI.Incidence.Coble.ActualSecondGeometry
