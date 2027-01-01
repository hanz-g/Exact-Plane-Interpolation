import EPIAlphaOriginalSecondAffineCenter
import EPIAlphaOriginalSecondBlowupSeam
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts

/-! The actual global Alpha second blowup, on an actual g-chart, has literal coefficient product
g·(τ/g)=τ. Its coefficient-zero ideal and exceptional ideal are read on the very same native
affine chart. This does not identify τ/g as the global old strict generator. -/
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
variable {t : central e ⟶ Surface W}

open TauCeti.Localization

abbrev AlphaSecondChartRing (V : Cover Y s) (t : central e ⟶ Surface W)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val)) :=
  ((alphaActualSecondCenter V t).ideal U).affineBlowup g (Localization.Away g)

abbrev alphaSecondChartArrow (V : Cover Y s) (t : central e ⟶ Surface W)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hg : g ∈ (alphaActualSecondCenter V t).ideal U) :
    Spec (CommRingCat.of (AlphaSecondChartRing V t U g)) ⟶ AlphaActualSecond V t :=
  TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away g) hg ≫
    (alphaActualSecondCenter V t).blowupChart U.property

theorem alpha_actual_second_chart_over_affine
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val)) (hg : g∈(alphaActualSecondCenter V t).ideal U) :
    alphaSecondChartArrow V t U g hg≫alphaActualSecondProjection V t =
      Spec.map (CommRingCat.ofHom (algebraMap (Γ(Surface W,U.val)) (AlphaSecondChartRing V t U g)))≫U.property.fromSpec := by
  change (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away g) hg≫
    (alphaActualSecondCenter V t).blowupChart U.property)≫(alphaActualSecondCenter V t).blowupToBase=_
  rw [Category.assoc,(alphaActualSecondCenter V t).blowupChart_blowupToBase U.property,
    ← Category.assoc,TauCeti.AlgebraicGeometry.affineBlowupι_toSpecCoeff]

theorem alpha_actual_second_chart_open
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hg : g ∈ (alphaActualSecondCenter V t).ideal U) :
    IsOpenImmersion (alphaSecondChartArrow V t U g hg) := by
  let _ : IsOpenImmersion ((alphaActualSecondCenter V t).blowupChart U.property) :=
    MorphismProperty.of_isPullback ((alphaActualSecondCenter V t).isPullback_blowupChart U.property)
      (inferInstance : IsOpenImmersion U.val.ι)
  change IsOpenImmersion (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away g) hg ≫
    (alphaActualSecondCenter V t).blowupChart U.property)
  infer_instance

abbrev alphaSecondRatio (V : Cover Y s) (t : central e ⟶ Surface W)
    (U : (Surface W).affineOpens) (g x : Γ(Surface W,U.val))
    (hx : x ∈ (alphaActualSecondCenter V t).ideal U) : AlphaSecondChartRing V t U g :=
  ⟨divBy x g,Ideal.divBy_mem_affineBlowup hx⟩

theorem alpha_actual_second_ratio_relation
    (U : (Surface W).affineOpens) (g x : Γ(Surface W,U.val))
    (hx : x ∈ (alphaActualSecondCenter V t).ideal U) :
    algebraMap Γ(Surface W,U.val) (AlphaSecondChartRing V t U g) g *
      alphaSecondRatio V t U g x hx =
      algebraMap Γ(Surface W,U.val) (AlphaSecondChartRing V t U g) x :=
  Ideal.algebraMap_mul_algHom_divBy (AlgHom.id Γ(Surface W,U.val)
    (AlphaSecondChartRing V t U g)) hx

theorem alpha_actual_second_exceptional_chart_ideal
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hg : g ∈ (alphaActualSecondCenter V t).ideal U) :
    let B := CommRingCat.of (AlphaSecondChartRing V t U g)
    (alphaActualSecondExceptionalIdeal V t).comap (alphaSecondChartArrow V t U g hg) =
      ofIdealTop ((Ideal.span (Set.singleton (algebraMap Γ(Surface W,U.val) B g))).map
        (Scheme.ΓSpecIso B).inv.hom) := by
  let J := alphaActualSecondCenter V t
  let B := CommRingCat.of (AlphaSecondChartRing V t U g)
  have hMap : (J.ideal U).map (algebraMap Γ(Surface W,U.val) B) =
      Ideal.span (Set.singleton (algebraMap Γ(Surface W,U.val) B g)) :=
    Ideal.map_algebraMap_affineBlowup (S := Localization.Away g) hg
  exact (Scheme.IdealSheafData.comap_affineBlowupι_blowupChart
    (I := J) (L := J) U.property (Localization.Away g) hg).trans
    (congrArg (fun I : Ideal B => ofIdealTop (I.map (Scheme.ΓSpecIso B).inv.hom)) hMap)

theorem alpha_actual_second_coefficient_chart_ideal
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hg : g ∈ (alphaActualSecondCenter V t).ideal U) :
    let B := CommRingCat.of (AlphaSecondChartRing V t U g)
    (t.ker.comap (alphaActualSecondProjection V t)).comap (alphaSecondChartArrow V t U g hg) =
      ofIdealTop ((Ideal.span (Set.singleton
        (algebraMap Γ(Surface W,U.val) B (alphaActualTau W U)))).map
        (Scheme.ΓSpecIso B).inv.hom) := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let J := alphaActualSecondCenter V t
  let B := CommRingCat.of (AlphaSecondChartRing V t U g)
  let φ := algebraMap Γ(Surface W,U.val) B
  have hτ : t.ker.ideal U = Ideal.span (Set.singleton (alphaActualTau W U)) :=
    (Scheme.Hom.ker_apply t U).trans (alpha_actual_affine_reduction_kernel h U)
  have hMap : (t.ker.ideal U).map φ = Ideal.span (Set.singleton (φ (alphaActualTau W U))) :=
    (congrArg (Ideal.map φ) hτ).trans ((Ideal.map_span _ _).trans
      (congrArg Ideal.span (Set.image_singleton (f := ⇑φ) (a := alphaActualTau W U))))
  exact (Scheme.IdealSheafData.comap_affineBlowupι_blowupChart
    (I := J) (L := t.ker) U.property (Localization.Away g) hg).trans
    (congrArg (fun I : Ideal B => ofIdealTop (I.map (Scheme.ΓSpecIso B).inv.hom)) hMap)

end
end EPI.Incidence.Coble.ActualSecondGeometry
