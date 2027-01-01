import EPIAlphaOriginalSecondOldTauChartUnit
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The actual coefficient ideal is the product of the actual old
strict and exceptional ideals on each real native pair chart. -/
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

private abbrev specIdeal (A : CommRingCat.{u}) (I : Ideal A) : (Spec A).IdealSheafData :=
  ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)

private theorem specIdeal_mul (A : CommRingCat.{u}) (P Q : Ideal A) :
    specIdeal A P * specIdeal A Q = specIdeal A (P*Q) :=
  (ofIdealTop_mul _ _).symm.trans
    (congrArg ofIdealTop (Ideal.map_mul (Scheme.ΓSpecIso A).inv.hom P Q).symm)

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]
variable {t : central e ⟶ Surface W}

theorem alpha_actual_second_g_chart_component_product
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hp : (alphaActualSecondCenter V t).ideal U = Ideal.span
      (insert (alphaActualTau W U) (Set.singleton g)))
    (hr : ∀ x : Γ(Surface W,U.val), g*x ∈ Ideal.span (Set.singleton (alphaActualTau W U)) →
      x ∈ Ideal.span (Set.singleton (alphaActualTau W U))) :
    let J := (alphaActualSecondCenter V t).ideal U
    let hg : g ∈ J := (congrArg (fun L => g ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let b := alphaSecondChartArrow V t U g hg
    (alphaActualSecondOldLift a h).ker.comap b * (alphaActualSecondExceptionalIdeal V t).comap b =
      (t.ker.comap (alphaActualSecondProjection V t)).comap b := by
  let J := (alphaActualSecondCenter V t).ideal U
  let hg : g ∈ J := (congrArg (fun L => g ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let hτ : alphaActualTau W U ∈ J := (congrArg (fun L => alphaActualTau W U ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert _ _))
  let b := alphaSecondChartArrow V t U g hg
  let A := Γ(Surface W,U.val)
  let B := CommRingCat.of (AlphaSecondChartRing V t U g)
  let ψ := algebraMap A B
  let u : B := ψ g
  let w : B := alphaSecondRatio V t U g (alphaActualTau W U) hτ
  let τ : B := ψ (alphaActualTau W U)
  have hX : (alphaActualSecondOldLift a h).ker.comap b = specIdeal B (Ideal.span (Set.singleton w)) :=
    alpha_actual_second_native_old_ideal a h U g hp hr
  have hE : (alphaActualSecondExceptionalIdeal V t).comap b = specIdeal B (Ideal.span (Set.singleton u)) :=
    alpha_actual_second_exceptional_chart_ideal U g hg
  have hC : (t.ker.comap (alphaActualSecondProjection V t)).comap b =
      specIdeal B (Ideal.span (Set.singleton τ)) := alpha_actual_second_coefficient_chart_ideal h U g hg
  have hMul : u*w=τ := alpha_actual_second_ratio_relation U g (alphaActualTau W U) hτ
  exact (congrArg₂ (· * ·) hX hE).trans ((specIdeal_mul B _ _).trans
    ((congrArg (specIdeal B) (Ideal.span_singleton_mul_span_singleton w u)).trans
      ((congrArg (fun z : B => specIdeal B (Ideal.span (Set.singleton z)))
        ((mul_comm w u).trans hMul)).trans hC.symm)))

theorem alpha_actual_second_tau_chart_component_product
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens)
    (hτ : alphaActualTau W U ∈ (alphaActualSecondCenter V t).ideal U) :
    let b := alphaSecondChartArrow V t U (alphaActualTau W U) hτ
    (alphaActualSecondOldLift a h).ker.comap b * (alphaActualSecondExceptionalIdeal V t).comap b =
      (t.ker.comap (alphaActualSecondProjection V t)).comap b := by
  intro b
  rw [alpha_actual_second_old_tau_chart_unit a h U hτ,← one_eq_top,one_mul]
  exact (alpha_actual_second_exceptional_chart_ideal U (alphaActualTau W U) hτ).trans
    (alpha_actual_second_coefficient_chart_ideal h U (alphaActualTau W U) hτ).symm

end
end EPI.Incidence.Coble.ActualSecondGeometry
