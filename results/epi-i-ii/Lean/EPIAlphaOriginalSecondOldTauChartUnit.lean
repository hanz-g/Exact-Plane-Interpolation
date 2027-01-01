import EPIAlphaOriginalSecondNativeOldRatioCartesian
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-! The parameter-direction chart of the actual Alpha blowup has no
old strict component. The coefficient and exceptional cut agree
there, and the original old centre Cartier divisor has dense
complement. This proves schematic (unit ideal) absence, not just a
set-theoretic convention for the second chart. -/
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

open TopologicalSpace

theorem alpha_actual_second_old_tau_chart_unit
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens)
    (hτ : alphaActualTau W U ∈ (alphaActualSecondCenter V t).ideal U) :
    (alphaActualSecondOldLift a h).ker.comap
      (alphaSecondChartArrow V t U (alphaActualTau W U) hτ) = ⊤ := by
  let i := alphaActualSecondOldLift a h
  let b := alphaSecondChartArrow V t U (alphaActualTau W U) hτ
  let π := alphaActualSecondProjection V t
  let C := t.ker.comap π
  let E := alphaActualSecondExceptionalIdeal V t
  let D := FiberEquation.center V
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let _ : IsClosedImmersion i := alpha_actual_old_lift_closed a h
  let _ : IsOpenImmersion b := alpha_actual_second_chart_open U (alphaActualTau W U) hτ
  have hCE : C.comap b = E.comap b :=
    (alpha_actual_second_coefficient_chart_ideal h U (alphaActualTau W U) hτ).trans
      (alpha_actual_second_exceptional_chart_ideal U (alphaActualTau W U) hτ).symm
  have hD : E.comap i = D := alpha_actual_second_seam_ideal a h
  have hi : i ≫ π = t := alpha_actual_old_lift_over_first a h
  have hT : (t.ker.support : Set (Surface W)) = Set.range t := by
    rw [Scheme.Hom.support_ker,t.isClosedEmbedding.isClosed_range.closure_eq]
  have hX : (i.ker.support : Set (AlphaActualSecond V t)) = Set.range i := by
    rw [Scheme.Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
  let O : (central e).Opens := i ⁻¹ᵁ b.opensRange
  have hContain : ∀ x : central e, x ∈ O → x ∈ D.support := by
    intro x hx
    have hx' : i x ∈ b.opensRange := hx
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp hx'
    have hC₀ : i x ∈ C.support := by
      rw [Scheme.IdealSheafData.support_comap]
      change π (i x) ∈ t.ker.support
      have hxy := congrArg (fun z : central e ⟶ Surface W => z x) hi
      change π (i x) = t x at hxy
      rw [hxy]
      exact hT.ge (Set.mem_range_self x)
    have hCy : y ∈ (C.comap b).support := by
      rw [Scheme.IdealSheafData.support_comap]
      change b y ∈ C.support
      exact hy.symm ▸ hC₀
    have hEy : y ∈ (E.comap b).support := hCE ▸ hCy
    have hE₀ : i x ∈ E.support := by
      rw [Scheme.IdealSheafData.support_comap] at hEy
      change b y ∈ E.support at hEy
      exact hy ▸ hEy
    rw [← hD,Scheme.IdealSheafData.support_comap]
    exact hE₀
  have hEmpty : ∀ x : central e, x ∉ O := by
    intro x hx
    have hd : Dense (D.support.compl : Set (central e)) :=
      (alpha_actual_center_effectiveCartier a h).dense_support_compl
    obtain ⟨z,hzO,hzD⟩ := dense_iff_inter_open.mp hd (O : Set (central e)) O.isOpen ⟨x,hx⟩
    exact hzD (hContain z hzO)
  apply (Scheme.IdealSheafData.comap_eq_top_iff i.ker b).mpr
  apply top_unique
  intro y _
  change b y ∉ i.ker.support
  intro hy
  obtain ⟨x,hx⟩ := hX.le hy
  apply hEmpty x
  change i x ∈ b.opensRange
  exact Scheme.Hom.mem_opensRange.mpr ⟨y,hx.symm⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
