import EPIActualAffineOpenSpecRingRead
import EPIActualIdealAffineComapThin
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Read an actual principal pullback ideal on the very same affine
ambient open by the native Spec section isomorphism. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_affine_open_ideal_span_from_native_Spec
    {R : CommRingCat.{u}} {Y : Scheme.{u}} (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (U : Y.affineOpens) (hU : a.opensRange = U.val)
    (h : (⊤ : (Spec R).Opens) ≤ a ⁻¹ᵁ U.val) (J : Y.IdealSheafData)
    (d : R) (hJ : J.comap a =
      ofIdealTop ((Ideal.span (Set.singleton d)).map (Scheme.ΓSpecIso R).inv.hom)) :
    J.ideal U = Ideal.span (Set.singleton ((actualAffineOpenSpecRead a U.val hU h).symm d)) := by
  let e := actualAffineOpenSpecRead a U.val hU h
  let A : (Spec R).affineOpens := ⟨⊤,isAffineOpen_top (Spec R)⟩
  let σ := Scheme.ΓSpecIso R
  let q := a.appLE U.val ⊤ h
  let P : Ideal R := Ideal.span (Set.singleton d)
  have hL : (J.comap a).ideal A = (J.ideal U).map q.hom :=
    EPI.ActualIdealAffineComapThin.actual_native_ideal_comap_of_le J a U A h
  have hTop : (J.comap a).ideal A = P.map σ.inv.hom := by
    calc
      _ = (J.comap a).sections (⊤ : (Spec R).Opens) := ((J.comap a).sections_eq_ideal A).symm
      _ = _ := by rw [hJ,sections_ofIdealTop_top]
  have hM := congrArg (Ideal.map σ.hom.hom) (hL.symm.trans hTop)
  have hrs : σ.hom.hom.comp σ.inv.hom = RingHom.id R :=
    RingHom.ext (Iso.inv_hom_id_apply σ)
  have hre : σ.hom.hom.comp q.hom = e.toRingHom :=
    RingHom.ext (fun x => (actual_affine_open_Spec_read_apply a U.val hU h x).symm)
  rw [Ideal.map_map,Ideal.map_map,hre,hrs,Ideal.map_id] at hM
  have hs : (Ideal.span (Set.singleton (e.symm d))).map e.toRingHom = P := by
    rw [Ideal.map_span]
    exact (congrArg (fun s : Set R => Ideal.span s)
      (Set.image_singleton (f := fun z : Γ(Y,U.val) => e z) (a := e.symm d))).trans
      (congrArg (fun z : R => Ideal.span (Set.singleton z)) (e.apply_symm_apply d))
  exact e.idealComapOrderIso.symm.injective (hM.trans hs.symm)

end EPI.ActualAffineOpenSpecRingRead
