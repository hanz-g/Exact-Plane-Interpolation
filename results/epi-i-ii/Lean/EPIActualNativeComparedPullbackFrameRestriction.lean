import EPIActualClosedBoundaryCoordinateReadback
import EPIPaperISexticOriginalCobleDVRSecondWGammaHorizontalPullbackFrame
import EPIActualNativePullbackFrameAmbientSection
import EPIActualNativeFrameCommonRefinement

/-! Restricting an actual compared pullback frame does not choose
another generator. The source and comparison isomorphism are fixed. -/
noncomputable section
namespace EPI.ActualHorizontalPullbackFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativePullbackSections
open EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

theorem compared_pullback_frame_ambient_native_section
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules)
    (N : X.Modules) (E : N ≅ (pullback f).obj M)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    ambientCompatibleFrameSection N (f ⁻¹ᵁ U) (comparedPullbackFrame f U M N E e) =
      E.inv.app (f ⁻¹ᵁ U) (actualNativePullSection f M U (ambientCompatibleFrameSection M U e)) := by
  let V := f ⁻¹ᵁ U
  let P : X.Modules := (pullback f).obj M
  let F := pullbackOpenFrame f U M e
  let s := (P.restrict V.ι).unitHomEquivTop F.hom
  have h₁ : ambientCompatibleFrameSection N V (comparedPullbackFrame f U M N E e) =
      E.inv.app V (ambientCompatibleFrameSection P V F) :=
    EPI.ActualClosedBoundary.nativeOpenTopLinearEquiv_natural E.inv V s
  exact h₁.trans (congrArg (E.inv.app V).hom (actual_pullback_open_frame_ambient_section f U M e))

theorem compared_pullback_frame_restrict_native
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (M : Y.Modules)
    (N : X.Modules) (E : N ≅ (pullback f).obj M)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    restrictNativeFrame N (homOfLE (f.preimage_mono h)) (comparedPullbackFrame f U M N E e) =
      comparedPullbackFrame f V M N E (restrictNativeFrame M (homOfLE h) e) := by
  let P : X.Modules := (pullback f).obj M
  let V' := f ⁻¹ᵁ V
  let U' := f ⁻¹ᵁ U
  let i : V' ⟶ U' := homOfLE (f.preimage_mono h)
  let a := ambientCompatibleFrameSection M U e
  let e' := restrictNativeFrame M (homOfLE h) e
  let e₀ := restrictNativeFrame N i (comparedPullbackFrame f U M N E e)
  let e₁ := comparedPullbackFrame f V M N E e'
  have h₀ : ambientCompatibleFrameSection N V' e₀ =
      N.presheaf.map i.op (E.inv.app U' (actualNativePullSection f M U a)) :=
    (actual_over_site_frame_section_restrict N (f.preimage_mono h) (comparedPullbackFrame f U M N E e)).trans
      (congrArg (N.presheaf.map i.op).hom (compared_pullback_frame_ambient_native_section f U M N E e))
  have hNat : N.presheaf.map i.op (E.inv.app U' (actualNativePullSection f M U a)) =
      E.inv.app V' (P.presheaf.map i.op (actualNativePullSection f M U a)) :=
    (ConcreteCategory.congr_hom (E.inv.mapPresheaf.naturality i.op) (actualNativePullSection f M U a)).symm
  have hj : ((Opens.map f.base).map (homOfLE h)) = i := Subsingleton.elim _ _
  have hp : actualNativePullSection f M V (ambientCompatibleFrameSection M V e') =
      P.presheaf.map i.op (actualNativePullSection f M U a) :=
    (congrArg (actualNativePullSection f M V) (actual_over_site_frame_section_restrict M h e)).trans
      ((actualNativePullSection_restrict f M (homOfLE h) a).trans
        (congrArg (fun x => P.presheaf.map x.op (actualNativePullSection f M U a)) hj))
  have h₁ : ambientCompatibleFrameSection N V' e₁ =
      E.inv.app V' (P.presheaf.map i.op (actualNativePullSection f M U a)) :=
    (compared_pullback_frame_ambient_native_section f V M N E e').trans
      (congrArg (E.inv.app V').hom hp)
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom N V' e₀).symm.trans
    ((congrArg (frameHom N V') (h₀.trans (hNat.trans h₁.symm))).trans
      (ambientCompatibleFrameSection_hom N V' e₁))

end EPI.ActualHorizontalPullbackFrame
