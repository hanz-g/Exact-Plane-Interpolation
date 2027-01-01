import EPIPaperIThicknessApply
import EPIPaperISeamGeometry
import EPI.SeamIntegralFiberThree
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! Actual native Family parameter product gives the inverse exceptional class on every actual bridge whose old trace is Cartier. Shared slow/fast consumer; no assumed split or invented trace. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
open EPI.Incidence.Coble.Hypersurface (principal)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
/-- For an actual semistable total curve, any marked bridge lying in the
second component has its exceptional line determined by the transverse
old trace. The parameter product is the actual one recorded by Family. -/
theorem _root_.EPI.Incidence.Coble.Thickness.Family.actual_bridge_exceptional_trace_class
    {K : Type u} [Field K] {X Z : Scheme.{u}}
    {p : X ⟶ SpecOf (PowerSeries K)} {D O E : X.IdealSheafData}
    (c : Thickness.Family p D O E) (θ : Z ⟶ X)
    (hθ : D ≤ θ.ker) (hE₀ : E.IsEffectiveCartier)
    (hQ : (O.comap θ).IsEffectiveCartier) :
    LineBundleClass.pullback θ (mk hE₀.toInvertibleSheaf) =
      (mk hQ.toInvertibleSheaf)⁻¹ := by
  let q := D.subschemeι
  let U := principal (PowerSeries.X : PowerSeries K)
  let _ : Flat (q ≫ p) := c.flat
  have hU : U.IsEffectiveCartier := by
    dsimp only [U,principal,BlowCenter.sheaf]
    rw [Ideal.map_span,Set.image_singleton]
    exact isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
      (IsSMulRegular.of_ne_zero PowerSeries.X_ne_zero)
  let hU' := hU.comap (q ≫ p)
  have hProd : U.comap (q ≫ p) = (O.comap q) * (E.comap q) := by
    calc
      _ = (U.comap p).comap q := comap_comp U q p
      _ = (O*E).comap q := congrArg (fun I => I.comap q) c.divisor
      _ = _ := comap_mul O E q
  let hOE : ((O.comap q)*(E.comap q)).IsEffectiveCartier := hProd ▸ hU'
  let hO := hOE.of_mul_left
  let hE := hOE.of_mul_right
  have hUone : mk hU.toInvertibleSheaf = 1 := Subsingleton.elim _ _
  have hProdClass : mk hO.toInvertibleSheaf * mk hE.toInvertibleSheaf = 1 := by
    calc
      _ = mk (TauCeti.isEffectiveCartier_mul hO hE).toInvertibleSheaf :=
        (mk_toInvertibleSheaf_mul hO hE).symm
      _ = mk hU'.toInvertibleSheaf := mk_toInvertibleSheaf_congr _ _ hProd.symm
      _ = LineBundleClass.pullback (q ≫ p) (mk hU.toInvertibleSheaf) :=
        (hU.pullback_mk_toInvertibleSheaf hU').symm
      _ = 1 := by rw [hUone,pullback_one]
  have hInv : mk hE.toInvertibleSheaf = (mk hO.toInvertibleSheaf)⁻¹ :=
    eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hProdClass)
  let r := IsClosedImmersion.lift q θ (D.ker_subschemeι.trans_le hθ)
  have hr : r ≫ q = θ := IsClosedImmersion.lift_fac _ _ _
  have hQr : (O.comap q).comap r = O.comap θ :=
    ((comap_comp O r q).symm).trans (congrArg O.comap hr)
  let hQrC : ((O.comap q).comap r).IsEffectiveCartier := hQr.symm ▸ hQ
  have hRes : LineBundleClass.pullback r (mk hO.toInvertibleSheaf) =
      mk hQ.toInvertibleSheaf :=
    (hO.pullback_mk_toInvertibleSheaf hQrC).trans
      (mk_toInvertibleSheaf_congr hQrC hQ hQr)
  have hComp : LineBundleClass.pullback r (LineBundleClass.pullback q (mk hE₀.toInvertibleSheaf)) =
      LineBundleClass.pullback θ (mk hE₀.toInvertibleSheaf) := by
    rw [pullback_comp,hr]
  calc
    _ = LineBundleClass.pullback r
        (LineBundleClass.pullback q (mk hE₀.toInvertibleSheaf)) := hComp.symm
    _ = LineBundleClass.pullback r (mk hE.toInvertibleSheaf) :=
      congrArg (LineBundleClass.pullback r) (hE₀.pullback_mk_toInvertibleSheaf hE)
    _ = LineBundleClass.pullback r ((mk hO.toInvertibleSheaf)⁻¹) :=
      congrArg (LineBundleClass.pullback r) hInv
    _ = (LineBundleClass.pullback r (mk hO.toInvertibleSheaf))⁻¹ := pullback_inv r _
    _ = (mk hQ.toInvertibleSheaf)⁻¹ := congrArg Inv.inv hRes


end
end EPI.Incidence.Coble.RulingPoint
