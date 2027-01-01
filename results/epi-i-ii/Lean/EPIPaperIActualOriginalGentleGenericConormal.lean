import EPIPaperIActualGentleStrictConormalOldClass
import EPIPaperISectionCurveSquares
import EPIPaperIEulerPair
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! The same original unscaled slow curve is the actual geometric generic
fibre of the second strict total, and its conormal line is the actual
pullback of that total's conormal, through the closed ideal square. -/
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
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] EPI.Incidence.Coble.Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

theorem actual_original_gentle_generic_conormal
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s) :
    ∃ q : (FiberEquation.curve v 6 s).subscheme ⟶ (gentleStrict V t).subscheme,
      IsPullback q (curveMap v 6 s) (baseMap (gentleStrict V t) (diskMap V t))
        (PlaneBase.ofRing (genericMap K)) ∧
      mk ((InvertibleSheaf.pullback q).obj
        (conormalBundle (actual_gentle_strict_cartier a h))) =
      mk (conormalBundle N.gentle.cartier) := by
  let D := gentleStrict V t
  let C := FiberEquation.curve v 6 s
  let hD := actual_gentle_strict_cartier a h
  let hC := N.gentle.cartier
  have := d.slow.closed
  obtain ⟨l,b,⟨p,z⟩,⟨q₀,c⟩⟩ := d.original.diagram
  have e₀ := ker_eq_comap_of_isPullback
    (ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W)) c
  have e : D.comap l = C := by
    change (ModifiedFamily.modified (alphaActualSecondCenter V t) (slowIdeal V W)).ker.comap l =
      FiberEquation.curve v 6 s
    rw [← e₀, ker_subschemeι, SmoothFiber.scale_curve v hμ]
  obtain ⟨q,hq⟩ := ModifiedFamily.closed_over e
  have hp : IsPullback q (curveMap v 6 s)
      (baseMap D (diskMap V t)) (PlaneBase.ofRing (genericMap K)) :=
    hq.flip.paste_vert b
  let hCl : (D.comap l).IsEffectiveCartier := e.symm ▸ hC
  have hc : LineBundleClass.pullback l (mk hD.toInvertibleSheaf) =
      mk hC.toInvertibleSheaf :=
    (hD.pullback_mk_toInvertibleSheaf hCl).trans (mk_toInvertibleSheaf_congr hCl hC e)
  refine ⟨q,hp,?_⟩
  change mk ((InvertibleSheaf.pullback q).obj (conormalBundle hD)) =
    mk (conormalBundle hC)
  calc
    _ = LineBundleClass.pullback q (mk (conormalBundle hD)) :=
      (LineBundleClass.pullback_mk q (conormalBundle hD)).symm
    _ = LineBundleClass.pullback q
        (LineBundleClass.pullback D.subschemeι (mk hD.toInvertibleSheaf)) :=
      congrArg (LineBundleClass.pullback q)
        (LineBundleClass.pullback_mk D.subschemeι hD.toInvertibleSheaf).symm
    _ = LineBundleClass.pullback (q ≫ D.subschemeι) (mk hD.toInvertibleSheaf) :=
      LineBundleClass.pullback_comp q D.subschemeι _
    _ = LineBundleClass.pullback (C.subschemeι ≫ l) (mk hD.toInvertibleSheaf) :=
      congrArg (fun j => LineBundleClass.pullback j (mk hD.toInvertibleSheaf)) hq.w.symm
    _ = LineBundleClass.pullback C.subschemeι
        (LineBundleClass.pullback l (mk hD.toInvertibleSheaf)) :=
      (LineBundleClass.pullback_comp C.subschemeι l _).symm
    _ = LineBundleClass.pullback C.subschemeι (mk hC.toInvertibleSheaf) :=
      congrArg (LineBundleClass.pullback C.subschemeι) hc
    _ = _ := LineBundleClass.pullback_mk C.subschemeι hC.toInvertibleSheaf

end
end EPI.Incidence.Coble.ActualSecondGeometry
