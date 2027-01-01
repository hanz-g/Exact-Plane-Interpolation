import EPIPaperIModifiedTotals
import EPIAlphaOriginalSecondBlowupSeam
import EPI.SeamFiberEquationSpecial
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier

/-! The actual slow strict-curve ideal is invertible on the original
second blowup. Its pullback to the actual old surface is exactly the
first marked exceptional ideal class: the center line cancels through
the physical total-transform factorization. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

theorem actual_gentle_strict_cartier (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (gentleStrict V t).IsEffectiveCartier :=
  (a.family.surface.2.isEffectiveCartier).of_comap_blowupToBase_eq_pow_mul (m:=1)
    (by simpa only [pow_one] using (ModifiedCentre.totals a h).2)

theorem actual_gentle_strict_ideal_class (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    mk (actual_gentle_strict_cartier a h).toInvertibleSheaf =
      LineBundleClass.pullback (alphaActualSecondProjection V t)
        (mk a.family.surface.2.isEffectiveCartier.toInvertibleSheaf) *
      (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf)⁻¹ := by
  let E := alphaActualSecondExceptionalIdeal V t
  let hE : E.IsEffectiveCartier := alpha_actual_second_exceptional_cartier
  let hB := a.family.surface.2.isEffectiveCartier
  let hS := actual_gentle_strict_cartier a h
  let p := alphaActualSecondProjection V t
  have hEq : (slowIdeal V W).comap p = E ^ 1 * gentleStrict V t := by
    simpa only [pow_one] using (ModifiedCentre.totals a h).2
  have hTot := hB.pullback_mk_toInvertibleSheaf_eq_pow_mul (m:=1) hEq
  have hTot' : LineBundleClass.pullback p (mk hB.toInvertibleSheaf) =
      mk hE.toInvertibleSheaf * mk hS.toInvertibleSheaf := by
    simpa only [pow_one] using hTot
  calc
    _ = (mk hE.toInvertibleSheaf)⁻¹ *
        (mk hE.toInvertibleSheaf * mk hS.toInvertibleSheaf) := by
        rw [← mul_assoc,inv_mul_cancel,one_mul]
    _ = (mk hE.toInvertibleSheaf)⁻¹ *
        LineBundleClass.pullback p (mk hB.toInvertibleSheaf) :=
        congrArg ((mk hE.toInvertibleSheaf)⁻¹ * ·) hTot'.symm
    _ = _ := mul_comm _ _

theorem actual_gentle_strict_old_ideal_class (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    LineBundleClass.pullback (alphaActualSecondOldLift a h)
      (mk (actual_gentle_strict_cartier a h).toInvertibleSheaf) =
      mk (ExceptionalWeight.one_component h.apart 0).isEffectiveCartier.toInvertibleSheaf := by
  let B := slowIdeal V W
  let hB : B.IsEffectiveCartier := a.family.surface.2.isEffectiveCartier
  let C := FiberEquation.center V
  let hC : C.IsEffectiveCartier := alpha_actual_center_effectiveCartier a h
  let E₀ := ExceptionalWeight.point (specialList e) 0
  let hE₀ : E₀.IsEffectiveCartier := (ExceptionalWeight.one_component h.apart 0).isEffectiveCartier
  have hBC : B.comap t = C * E₀ := FiberEquation.special_slow h a.family.toGlobal
  let hBC' : (B.comap t).IsEffectiveCartier := hBC.symm ▸ TauCeti.isEffectiveCartier_mul hC hE₀
  have hClass : LineBundleClass.pullback t (mk hB.toInvertibleSheaf) =
      mk hC.toInvertibleSheaf * mk hE₀.toInvertibleSheaf :=
    (hB.pullback_mk_toInvertibleSheaf hBC').trans
      ((mk_toInvertibleSheaf_congr hBC' (TauCeti.isEffectiveCartier_mul hC hE₀) hBC).trans
        (mk_toInvertibleSheaf_mul hC hE₀))
  let j := alphaActualSecondOldLift a h
  let E₂ := alphaActualSecondExceptionalIdeal V t
  let hE₂ : E₂.IsEffectiveCartier := alpha_actual_second_exceptional_cartier
  have hTrace : E₂.comap j = C := alpha_actual_second_seam_ideal a h
  let hTraceC : (E₂.comap j).IsEffectiveCartier := hTrace.symm ▸ hC
  have hEClass : LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf) = mk hC.toInvertibleSheaf :=
    (hE₂.pullback_mk_toInvertibleSheaf hTraceC).trans (mk_toInvertibleSheaf_congr hTraceC hC hTrace)
  let p := alphaActualSecondProjection V t
  have hjp : j ≫ p = t := alpha_actual_old_lift_over_first a h
  have hRight : LineBundleClass.pullback j (mk (actual_gentle_strict_cartier a h).toInvertibleSheaf) =
      LineBundleClass.pullback t (mk hB.toInvertibleSheaf) *
      (LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf))⁻¹ := by
    calc
      _ = LineBundleClass.pullback j
          (LineBundleClass.pullback p (mk hB.toInvertibleSheaf) * (mk hE₂.toInvertibleSheaf)⁻¹) :=
        congrArg (LineBundleClass.pullback j) (actual_gentle_strict_ideal_class a h)
      _ = LineBundleClass.pullback j (LineBundleClass.pullback p (mk hB.toInvertibleSheaf)) *
          (LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf))⁻¹ := by
        rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_inv]
      _ = LineBundleClass.pullback (j ≫ p) (mk hB.toInvertibleSheaf) *
          (LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf))⁻¹ :=
        congrArg (· * (LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf))⁻¹)
          (LineBundleClass.pullback_comp j p _)
      _ = _ := congrArg (fun q => LineBundleClass.pullback q (mk hB.toInvertibleSheaf) *
          (LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf))⁻¹) hjp
  calc
    _ = LineBundleClass.pullback t (mk hB.toInvertibleSheaf) *
        (LineBundleClass.pullback j (mk hE₂.toInvertibleSheaf))⁻¹ := hRight
    _ = (mk hC.toInvertibleSheaf * mk hE₀.toInvertibleSheaf) *
        (mk hC.toInvertibleSheaf)⁻¹ := congrArg₂ (· * ·) hClass (congrArg Inv.inv hEClass)
    _ = mk hE₀.toInvertibleSheaf := by rw [mul_comm (mk hC.toInvertibleSheaf),mul_assoc,mul_inv_cancel, mul_one]

end
end EPI.Incidence.Coble.ActualSecondGeometry
