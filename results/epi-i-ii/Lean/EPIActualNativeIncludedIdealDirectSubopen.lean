import EPIActualNativeDirectSubopenFrameSection

/-! The literal native section of a restricted ideal basis keeps
its exact included coefficient on every smaller actual open. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeLaurentChartReadback EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_included_ideal_direct_subopen_value
    {X : Scheme.{u}} (I : X.IdealSheafData) {U V : X.Opens} (h : V≤U)
    (a : O U.toScheme ≅ I.sheaf.restrict U.ι) :
    I.sheafι.app V (ambientCompatibleFrameSection I.sheaf V
      (nativeDirectSubopenFrame h I.sheaf a)) =
      X.presheaf.map (homOfLE h).op (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)) := by
  let i := homOfLE h
  let s := ambientCompatibleFrameSection I.sheaf U a
  have hs := native_direct_subopen_frame_ambient_section I.sheaf h a
  exact (congrArg (I.sheafι.app V).hom hs).trans
    (ConcreteCategory.congr_hom (I.sheafι.mapPresheaf.naturality i.op) s)

theorem actual_native_included_ideal_pair_product_direct_subopen
    {X : Scheme.{u}} (I J : X.IdealSheafData) {U V : X.Opens} (h : V≤U)
    (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
    (τ : Γ(X,⊤))
    (hProd :
      let x : Γ(X,U) := I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)
      let y : Γ(X,U) := J.sheafι.app U (ambientCompatibleFrameSection J.sheaf U b)
      x*y=X.presheaf.map U.leTop.op τ) :
    let x : Γ(X,V) := I.sheafι.app V (ambientCompatibleFrameSection I.sheaf V (nativeDirectSubopenFrame h I.sheaf a))
    let y : Γ(X,V) := J.sheafι.app V (ambientCompatibleFrameSection J.sheaf V (nativeDirectSubopenFrame h J.sheaf b))
    x*y=X.presheaf.map V.leTop.op τ := by
  let ρ := X.presheaf.map (homOfLE h).op
  let x : Γ(X,U) := I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)
  let y : Γ(X,U) := J.sheafι.app U (ambientCompatibleFrameSection J.sheaf U b)
  have hx := actual_native_included_ideal_direct_subopen_value I h a
  have hy := actual_native_included_ideal_direct_subopen_value J h b
  have hRes : ρ (X.presheaf.map U.leTop.op τ) = X.presheaf.map V.leTop.op τ := by
    have hi : U.leTop.op≫(homOfLE h).op = V.leTop.op := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom (X.presheaf.map_comp U.leTop.op (homOfLE h).op) τ).symm.trans
      (congrArg (fun i => X.presheaf.map i τ) hi)
  exact (congrArg₂ (fun z w : Γ(X,V) => z*w) hx hy).trans
    ((map_mul ρ.hom x y).symm.trans ((congrArg ρ.hom hProd).trans hRes))

end EPI.ActualNativePulledFrameUnit
