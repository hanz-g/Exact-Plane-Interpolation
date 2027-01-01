import BiranIINativeFixedAttachingTraceTransport
import BiranIINativeCentralCommonSeamReadback

/-! ONE actual central seam line isomorphism is constructed from the
FIXED original strict component and its original attaching line. Both
actual closed restrictions are read in this same module, via the true
closed inclusion and native pullback composition. This provides the
actual hOuter and hRange comparison before taking dimensions. -/
namespace BiranII.NativeCentralFixedSeamTrace
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativeClosedLineDiagram BiranII.NativeCentralCommonSeamReadback
open BiranII.NativeFixedAttachingTraceTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeCentralFixedOuterSeamIso
    {X X₀ R₀ P : Scheme.{u}} (I J : X.IdealSheafData) (M : X.Modules)
    (eX : I.subscheme ≅ X₀) (eR : (I ⊔ J).subscheme ≅ R₀)
    (j₀ : R₀ ⟶ X₀)
    (h : Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ eX.hom =
      eR.hom ≫ j₀)
    (M₀ : X₀.Modules) (eM : (pullback I.subschemeι).obj M ≅ (pullback eX.hom).obj M₀)
    (w₀ : R₀ ≅ P) (T : P.Modules)
    (e₀ : (pullback j₀).obj M₀ ≅ (pullback w₀.hom).obj T) :
    (pullback (I ⊔ J).subschemeι).obj M ≅ (pullback (eR ≪≫ w₀).hom).obj T :=
  (nativeClosedRestrictionAmbientIso (show I ≤ I ⊔ J from le_sup_left) M).symm ≪≫
    nativeFixedAttachingTraceIso eX eR
      (Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left))
      j₀ h eM w₀ T e₀

private theorem native_comp_inverse_value {S : Scheme.{u}} {A B C : S.Modules}
    (E : A ≅ B) (F : A ≅ C) (u : Γ(A,⊤)) (v : Γ(B,⊤))
    (hv : v = E.hom.app ⊤ u) : (E.symm ≪≫ F).hom.app ⊤ v = F.hom.app ⊤ u := by
  have hId : E.inv.app ⊤ (E.hom.app ⊤ u) = u :=
    congrArg (fun f : A ⟶ A => f.app ⊤ u) E.hom_inv_id
  change F.hom.app ⊤ (E.inv.app ⊤ v) = F.hom.app ⊤ u
  exact congrArg (fun z => F.hom.app ⊤ z)
    ((congrArg (fun z => E.inv.app ⊤ z) hv).trans hId)

theorem actual_native_central_fixed_outer_seam_iso_app
    {X X₀ R₀ P : Scheme.{u}} (I J : X.IdealSheafData) (M : X.Modules)
    (eX : I.subscheme ≅ X₀) (eR : (I ⊔ J).subscheme ≅ R₀)
    (j₀ : R₀ ⟶ X₀)
    (h : Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ eX.hom =
      eR.hom ≫ j₀)
    (M₀ : X₀.Modules) (eM : (pullback I.subschemeι).obj M ≅ (pullback eX.hom).obj M₀)
    (w₀ : R₀ ≅ P) (T : P.Modules)
    (e₀ : (pullback j₀).obj M₀ ≅ (pullback w₀.hom).obj T)
    :
    let A : I.subscheme.Modules := (pullback I.subschemeι).obj M
    let j : (I ⊔ J).subscheme ⟶ I.subscheme :=
      Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left)
    let B : (I ⊔ J).subscheme.Modules := (pullback j).obj A
    let C : (I ⊔ J).subscheme.Modules := (pullback (I ⊔ J).subschemeι).obj M
    let D : (I ⊔ J).subscheme.Modules := (pullback (eR ≪≫ w₀).hom).obj T
    let E : B ≅ C := nativeClosedRestrictionAmbientIso (show I ≤ I ⊔ J from le_sup_left) M
    let F : B ≅ D := nativeFixedAttachingTraceIso eX eR j j₀ h eM w₀ T e₀
    ∀ (u : Γ(B,⊤)) (y : Γ(C,⊤)), y = E.hom.app ⊤ u →
      (nativeCentralFixedOuterSeamIso I J M eX eR j₀ h M₀ eM w₀ T e₀).hom.app ⊤ y =
        F.hom.app ⊤ u := by
  intro A j B C D E F u y hy
  have hIso : nativeCentralFixedOuterSeamIso I J M eX eR j₀ h M₀ eM w₀ T e₀ =
      E.symm ≪≫ F := rfl
  exact (congrArg (fun e : C ≅ D => e.hom.app ⊤ y) hIso).trans
    (@native_comp_inverse_value (I ⊔ J).subscheme B C D E F u y hy)

/-- Read the actual vertical restriction through the SAME global seam
module isomorphism, along the actual local-to-global vertical and
attaching isomorphisms. This constructs the comparison to the local
canonical target from the global line, not a second arbitrary target. -/
theorem actual_native_central_same_seam_vertical_trace
    {X B R P : Scheme.{u}} (I J : X.IdealSheafData) (M : X.Modules)
    (eB : B ≅ J.subscheme) (eR : R ≅ (I ⊔ J).subscheme)
    (j : R ⟶ B)
    (h : j ≫ eB.hom =
      eR.hom ≫ Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right))
    (N : B.Modules) (eN : N ≅ (pullback eB.hom).obj ((pullback J.subschemeι).obj M))
    (w : (I ⊔ J).subscheme ≅ P) (T : P.Modules)
    (eC : (pullback (I ⊔ J).subschemeι).obj M ≅ (pullback w.hom).obj T)
    (s : Γ(nativePushPullLine J.subschemeι M,⊤)) (t : Γ(T,⊤))
    (hs : eC.hom.app ⊤
      ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s) =
        actualNativePullSection w.hom T ⊤ t) :
    let j₀ := Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right)
    let e₀ := nativeClosedRestrictionAmbientIso (show J ≤ I ⊔ J from le_sup_right) M ≪≫ eC
    (nativeFixedAttachingTraceIso eB eR j j₀ h eN w T e₀).hom.app ⊤
      (actualNativePullSection j N ⊤
        (eN.inv.app ⊤ (actualNativePullSection eB.hom ((pullback J.subschemeι).obj M) ⊤ s))) =
      actualNativePullSection (eR ≪≫ w).hom T ⊤ t := by
  intro j₀ e₀
  let A := (pullback J.subschemeι).obj M
  let E := nativeClosedRestrictionAmbientIso (show J ≤ I ⊔ J from le_sup_right) M
  let u : Γ((pullback j₀).obj A,⊤) := actualNativePullSection j₀ A ⊤ s
  have hE : (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s =
      E.hom.app ⊤ u :=
    actual_native_closed_restriction_top_in_ambient (show J ≤ I ⊔ J from le_sup_right) M s
  have hOld : e₀.hom.app ⊤ (actualNativePullSection j₀ A ⊤ s) =
      actualNativePullSection w.hom T ⊤ t :=
    (congrArg (fun z => eC.hom.app ⊤ z) hE).symm.trans hs
  exact actual_native_fixed_attaching_trace_transport eB eR j j₀ h eN w T e₀ s t hOld

end
end BiranII.NativeCentralFixedSeamTrace
