import BiranIIOriginalFirstCenterChartRees
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Functoriality of the *original* affine parameter chart and its coefficient
Rees ideal. The surface is an arbitrary variable scheme over the field; the
two actual projection equations are precisely the equations satisfied by the
plane-motion parameter-product isomorphism. No concrete Proj or new model is
expanded when proving the chart comparison. Both actual ground proofs remain
typed hypotheses, with no choice of chart or marking changed. -/
namespace BiranII.NativeOriginalParameterChartTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
set_option autoImplicit false
noncomputable section
universe u

theorem actual_affine_parameter_chart_move_of_projections
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) (e : Y ⟶ Y)
    (E : pullback π (originalParameterProjection k) ⟶ pullback π (originalParameterProjection k))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hv' : (v ≫ e) ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hfst : E ≫ pullback.fst π (originalParameterProjection k) =
      pullback.fst π (originalParameterProjection k) ≫ e)
    (hsnd : E ≫ pullback.snd π (originalParameterProjection k) =
      pullback.snd π (originalParameterProjection k)) :
    originalSurfaceAffineParameterMap v π hv ≫ E =
      originalSurfaceAffineParameterMap (v ≫ e) π hv' := by
  let f0 : Spec (CommRingCat.of (Polynomial A)) ⟶ pullback π (originalParameterProjection k) :=
    originalSurfaceAffineParameterMap v π hv
  let f1 : Spec (CommRingCat.of (Polynomial A)) ⟶ pullback π (originalParameterProjection k) :=
    originalSurfaceAffineParameterMap (v ≫ e) π hv'
  let c : Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
  let ap : Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A)))
  let fS := pullback.fst π (originalParameterProjection k)
  let fT := pullback.snd π (originalParameterProjection k)
  have hf0 : f0 ≫ fS = c ≫ v := pullback.lift_fst _ _ _
  have hf1 : f1 ≫ fS = c ≫ (v ≫ e) := pullback.lift_fst _ _ _
  have ht0 : f0 ≫ fT = ap := pullback.lift_snd _ _ _
  have ht1 : f1 ≫ fT = ap := pullback.lift_snd _ _ _
  change f0 ≫ E = f1
  apply pullback.hom_ext
  · change (f0 ≫ E) ≫ fS = f1 ≫ fS
    calc
      _ = f0 ≫ (E ≫ fS) := Category.assoc _ _ _
      _ = f0 ≫ (fS ≫ e) := congrArg (fun a => f0 ≫ a) hfst
      _ = (f0 ≫ fS) ≫ e := (Category.assoc _ _ _).symm
      _ = (c ≫ v) ≫ e := congrArg (fun a => a ≫ e) hf0
      _ = c ≫ (v ≫ e) := Category.assoc _ _ _
      _ = _ := hf1.symm
  · change (f0 ≫ E) ≫ fT = f1 ≫ fT
    calc
      _ = f0 ≫ (E ≫ fT) := Category.assoc _ _ _
      _ = f0 ≫ fT := congrArg (fun a => f0 ≫ a) hsnd
      _ = ap := ht0
      _ = _ := ht1.symm

theorem actual_first_center_chart_ideal_move_of_projections
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) (e : Y ⟶ Y)
    (E : pullback π (originalParameterProjection k) ⟶ pullback π (originalParameterProjection k))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hv' : (v ≫ e) ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hfst : E ≫ pullback.fst π (originalParameterProjection k) =
      pullback.fst π (originalParameterProjection k) ≫ e)
    (hsnd : E ≫ pullback.snd π (originalParameterProjection k) =
      pullback.snd π (originalParameterProjection k))
    (I J : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : J.comap E = I) :
    originalFirstCenterChartIdeal (v ≫ e) π hv' J =
      originalFirstCenterChartIdeal v π hv I := by
  have hChart := actual_affine_parameter_chart_move_of_projections π e E v hv hv' hfst hsnd
  unfold originalFirstCenterChartIdeal
  rw [← hChart,comap_comp,hI]

end
end BiranII.NativeOriginalParameterChartTransport
