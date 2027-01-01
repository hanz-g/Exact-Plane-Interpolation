import EPIPaperIModifiedTotals
import EPIPaperIModifiedGeneric
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier

/-! The actual fast conormal line extends over the literal modified
curve of the original smoothing. Its class on every actual component
is the residual line (total transform minus eleven times the exceptional
ideal), and its pullback to the very same marked geometric generic curve
is the original conormal. No componentwise degree is assumed or asserted. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk pullback_mk mk_eq_mk_iff)
variable [CharZero K] [IsAlgClosed K]

theorem actual_swift_strict_cartier
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (swiftStrict V t).IsEffectiveCartier :=
  a.family.surface.1.isEffectiveCartier.of_comap_blowupToBase_eq_pow_mul (totals a h).1

def actual_swift_model_conormal
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    InvertibleSheaf (swiftStrict V t).subscheme :=
  (InvertibleSheaf.pullback (swiftStrict V t).subschemeι).obj
    (actual_swift_strict_cartier a h).toInvertibleSheaf

theorem actual_swift_model_conormal_component_class
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    {Y : Scheme.{u}} (b : Y ⟶ AlphaActualSecond V t) :
    mk ((InvertibleSheaf.pullback b).obj (actual_swift_strict_cartier a h).toInvertibleSheaf) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (b ≫ alphaActualSecondProjection V t)
        (mk a.family.surface.1.isEffectiveCartier.toInvertibleSheaf) /
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
        (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf)) ^ 11 := by
  have hC :
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (alphaActualSecondProjection V t) (mk a.family.surface.1.isEffectiveCartier.toInvertibleSheaf) =
      (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf) ^ 11 *
        mk (actual_swift_strict_cartier a h).toInvertibleSheaf :=
    a.family.surface.1.isEffectiveCartier.pullback_mk_toInvertibleSheaf_eq_pow_mul
      (totals a h).1
  have hR := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback b) hC
  simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow] at hR
  rw [← pullback_mk, hR, mul_div_cancel_left]

theorem actual_swift_model_conormal_generic
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    ∃ l : Surface (coordsOf v) ⟶ AlphaActualSecond V t,
      IsPullback l (family (coordsOf v))
        (alphaActualSecondProjection V t ≫ family W) (PlaneBase.ofRing (genericMap K)) ∧
      ∃ p : (curve v 67 f).subscheme ⟶ (swiftStrict V t).subscheme,
        IsPullback (curve v 67 f).subschemeι p l (swiftStrict V t).subschemeι ∧
        Nonempty
          (((InvertibleSheaf.pullback p).obj (actual_swift_model_conormal a h)).obj ≅
          ((InvertibleSheaf.pullback (curve v 67 f).subschemeι).obj
            a.geometric.relative.1.isEffectiveCartier.toInvertibleSheaf).obj) := by
  obtain ⟨g, hg, hFast, _⟩ := a.geometric.comparison
  have hz := ModifiedFamily.avoids V h hg
  obtain ⟨l, hB⟩ := ModifiedFamily.away (alphaActualSecondCenter V t) g hz
  have hlg : l ≫ alphaActualSecondProjection V t = g :=
    hB.w.symm.trans (Category.id_comp g)
  have hE : (alphaActualSecondExceptionalIdeal V t).comap l = 1 := by
    change ((alphaActualSecondCenter V t).comap (alphaActualSecondProjection V t)).comap l = 1
    rw [← comap_comp, hlg, one_eq_top, comap_eq_top_iff]
    exact top_unique (fun x _ ↦ hz x)
  have hD : (swiftStrict V t).comap l = curve v 67 f := by
    symm
    calc
      curve v 67 f = (fastIdeal V W).comap g := hFast.symm
      _ = (fastIdeal V W).comap (l ≫ alphaActualSecondProjection V t) :=
        congrArg (fun q ↦ (fastIdeal V W).comap q) hlg.symm
      _ = ((fastIdeal V W).comap (alphaActualSecondProjection V t)).comap l :=
        comap_comp _ _ _
      _ = (alphaActualSecondExceptionalIdeal V t ^ 11 * swiftStrict V t).comap l :=
        congrArg (fun I ↦ I.comap l) (totals a h).1
      _ = (swiftStrict V t).comap l := by
        rw [comap_mul, comap_pow, hE, one_pow, one_mul]
  obtain ⟨p, hp⟩ := ModifiedFamily.closed_over hD
  have hG : ((swiftStrict V t).comap l).IsEffectiveCartier :=
    hD.symm ▸ a.geometric.relative.1.isEffectiveCartier
  have hC :
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback l
        (mk (actual_swift_strict_cartier a h).toInvertibleSheaf) =
      mk a.geometric.relative.1.isEffectiveCartier.toInvertibleSheaf :=
    ((actual_swift_strict_cartier a h).pullback_mk_toInvertibleSheaf (g:=l) hG).trans
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_congr hG
        a.geometric.relative.1.isEffectiveCartier hD)
  refine ⟨l, ?_, p, hp, ?_⟩
  · simpa only [Category.id_comp] using hB.flip.paste_vert hg.square
  apply mk_eq_mk_iff.mp
  change mk ((InvertibleSheaf.pullback p).obj
    ((InvertibleSheaf.pullback (swiftStrict V t).subschemeι).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf)) =
    mk ((InvertibleSheaf.pullback (curve v 67 f).subschemeι).obj
      a.geometric.relative.1.isEffectiveCartier.toInvertibleSheaf)
  let c := mk (actual_swift_strict_cartier a h).toInvertibleSheaf
  let d := mk a.geometric.relative.1.isEffectiveCartier.toInvertibleSheaf
  calc
    mk ((InvertibleSheaf.pullback p).obj
      ((InvertibleSheaf.pullback (swiftStrict V t).subschemeι).obj
        (actual_swift_strict_cartier a h).toInvertibleSheaf)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback p
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (swiftStrict V t).subschemeι c) := by
          dsimp only [c]
          rw [pullback_mk, pullback_mk]
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (p ≫ (swiftStrict V t).subschemeι) c :=
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp _ _ _
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((curve v 67 f).subschemeι ≫ l) c := by rw [← hp.w]
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback (curve v 67 f).subschemeι
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback l c) :=
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp _ _ _).symm
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback (curve v 67 f).subschemeι d :=
      congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (curve v 67 f).subschemeι) hC
    _ = _ := pullback_mk _ _

end
end EPI.Incidence.Coble.ModifiedCentre
