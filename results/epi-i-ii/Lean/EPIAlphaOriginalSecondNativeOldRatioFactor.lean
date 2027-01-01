import EPIAlphaOriginalSecondNativeOldRatioQuotient
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! The Spec of the actual affine old-ratio quotient is the original
old lift over the *same* affine base. This is an equality of the
actual scheme arrows, not only their closed supports. -/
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

theorem alpha_actual_second_native_old_ratio_factor
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hg : g ∈ (alphaActualSecondCenter V t).ideal U)
    (f : AlphaSecondChartRing V t U g →+* Γ(central e,(alphaActualOldOpen h U).val))
    (hf : ∀ x : Γ(Surface W,U.val), f (algebraMap Γ(Surface W,U.val)
      (AlphaSecondChartRing V t U g) x) = alphaActualReduction h U x) :
    Spec.map (CommRingCat.ofHom f) ≫ alphaSecondChartArrow V t U g hg =
      (alphaActualOldOpen h U).property.fromSpec ≫ alphaActualSecondOldLift a h := by
  let J := alphaActualSecondCenter V t
  let π := alphaActualSecondProjection V t
  let i := alphaActualSecondOldLift a h
  let b := alphaSecondChartArrow V t U g hg
  let Uold := alphaActualOldOpen h U
  let k := Uold.property.fromSpec
  let _ : IsOpenImmersion k := IsAffineOpen.isOpenImmersion_fromSpec Uold.property
  let A := Γ(Surface W,U.val)
  let B := AlphaSecondChartRing V t U g
  let ψ := algebraMap A B
  let F := alphaActualReduction h U
  have hb : b ≫ π = Spec.map (CommRingCat.ofHom ψ) ≫ U.property.fromSpec :=
    alpha_actual_second_chart_over_affine U g hg
  have hF : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom ψ) =
      Spec.map (CommRingCat.ofHom F) :=
    ((Spec.map_comp (CommRingCat.ofHom ψ) (CommRingCat.ofHom f)).symm.trans
      (congrArg Spec.map (CommRingCat.ofHom_comp ψ f).symm)).trans
      (congrArg (fun ρ : A →+* Γ(central e,Uold.val) => Spec.map (CommRingCat.ofHom ρ))
        (RingHom.ext hf))
  have hOld : Spec.map (CommRingCat.ofHom F) ≫ U.property.fromSpec = k ≫ t := by
    change Spec.map (CommRingCat.ofHom (t.app U.val).hom) ≫ U.property.fromSpec = _
    rw [CommRingCat.ofHom_hom,t.app_eq_appLE (U := U.val)]
    exact IsAffineOpen.SpecMap_appLE_fromSpec t U.property Uold.property le_rfl
  have hNew : (Spec.map (CommRingCat.ofHom f) ≫ b) ≫ π = k ≫ t := by
    rw [Category.assoc,hb,←Category.assoc,hF,hOld]
  have hLift : (k ≫ i) ≫ π = k ≫ t := by
    rw [Category.assoc,alpha_actual_old_lift_over_first a h]
  have hc : (J.comap ((k ≫ i) ≫ π)).IsEffectiveCartier := by
    rw [hLift,Scheme.IdealSheafData.comap_comp]
    exact (alpha_actual_second_center_comap_cartier a h).comap k
  exact (J.blowup_hom_ext (hLift.trans hNew.symm) hc).symm

end
end EPI.Incidence.Coble.ActualSecondGeometry
