import BiranIINativeCentralFixedSeamTraceCore
/-! True original outer trace, now the actual input and output are explicit
typed telescope lets. Same underlying raw endpoint, same global seam
iso; exact raw independent literal audit. -/
namespace BiranII.NativeCentralFixedSeamTrace
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativeClosedLineDiagram BiranII.NativeCentralCommonSeamReadback
open BiranII.NativeFixedAttachingTraceTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_central_fixed_outer_seam_trace
    {X X₀ R₀ P : Scheme.{u}} (I J : X.IdealSheafData) (M : X.Modules)
    (eX : I.subscheme ≅ X₀) (eR : (I ⊔ J).subscheme ≅ R₀)
    (j₀ : R₀ ⟶ X₀)
    (h : Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ eX.hom =
      eR.hom ≫ j₀)
    (M₀ : X₀.Modules) (eM : (pullback I.subschemeι).obj M ≅ (pullback eX.hom).obj M₀)
    (w₀ : R₀ ≅ P) (T : P.Modules)
    (e₀ : (pullback j₀).obj M₀ ≅ (pullback w₀.hom).obj T)
    (s : Γ(M₀,⊤)) (t : Γ(T,⊤))
    (ht : e₀.hom.app ⊤ (actualNativePullSection j₀ M₀ ⊤ s) =
      actualNativePullSection w₀.hom T ⊤ t) :
    let A : I.subscheme.Modules := (pullback I.subschemeι).obj M
    let j : (I ⊔ J).subscheme ⟶ I.subscheme :=
      Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left)
    let B : (I ⊔ J).subscheme.Modules := (pullback j).obj A
    let C : (I ⊔ J).subscheme.Modules := (pullback (I ⊔ J).subschemeι).obj M
    let D : (I ⊔ J).subscheme.Modules := (pullback (eR ≪≫ w₀).hom).obj T
    let _F : B ≅ D := nativeFixedAttachingTraceIso eX eR j j₀ h eM w₀ T e₀
    let x : Γ(A,⊤) := eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ s)
    let y : Γ(C,⊤) := (actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) M).app ⊤ x
    let target : Γ(D,⊤) := actualNativePullSection (eR ≪≫ w₀).hom T ⊤ t
    (nativeCentralFixedOuterSeamIso I J M eX eR j₀ h M₀ eM w₀ T e₀).hom.app ⊤ y =
      target := by
  intro A j B C D F x y target
  let E : B ≅ C := nativeClosedRestrictionAmbientIso (show I ≤ I ⊔ J from le_sup_left) M
  let u : Γ(B,⊤) := actualNativePullSection j A ⊤ x
  have hE : y = E.hom.app ⊤ u :=
    actual_native_closed_restriction_top_in_ambient (show I ≤ I ⊔ J from le_sup_left) M x
  have hF : F.hom.app ⊤ u = target :=
    actual_native_fixed_attaching_trace_transport eX eR j j₀ h eM w₀ T e₀ s t ht
  have hHead : (nativeCentralFixedOuterSeamIso I J M eX eR j₀ h M₀ eM w₀ T e₀).hom.app ⊤ y =
      F.hom.app ⊤ u :=
    actual_native_central_fixed_outer_seam_iso_app I J M eX eR j₀ h M₀ eM w₀ T e₀ u y hE
  exact Eq.trans hHead hF

end
end BiranII.NativeCentralFixedSeamTrace
