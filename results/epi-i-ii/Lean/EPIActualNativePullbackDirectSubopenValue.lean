import EPIActualNativePulledProductSameInsertionSmallFrameValue

/-! Pulling back the literal direct restriction of a native frame
equals restricting the same already-pulled frame. The intermediate
source open may be arbitrary, which is essential for the actual old
g-preimage where range and named affine equality are propositional. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeLaurentChartReadback EPI.ActualOpenModuleFrame
open EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pullback_direct_subopen_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U R : Y.Opens} (hR : R≤U) (V : X.Opens)
    (hV : V≤f⁻¹ᵁ U) (hW : f⁻¹ᵁ R≤V)
    (a : O U.toScheme ≅ M.restrict U.ι) :
    let W := f⁻¹ᵁ R
    ambientCompatibleFrameSection ((pullback f).obj M) W
      (pullbackOpenFrame f R M (nativeDirectSubopenFrame hR M a)) =
      ((pullback f).obj M).presheaf.map (homOfLE hW).op
        (ambientCompatibleFrameSection ((pullback f).obj M) V
          (restrictedPulledProductFrame f M U V hV a)) := by
  let P := (pullback f).obj M
  let W := f⁻¹ᵁ R
  let s := ambientCompatibleFrameSection M U a
  let a' := nativeDirectSubopenFrame hR M a
  have ha : ambientCompatibleFrameSection M R a'=M.presheaf.map (homOfLE hR).op s :=
    native_direct_subopen_frame_ambient_section M hR a
  have h₁ : ambientCompatibleFrameSection P W (pullbackOpenFrame f R M a') =
      actualNativePullSectionLE f M U W (hW.trans hV) s :=
    (actual_pullback_open_frame_ambient_section f R M a').trans
      ((congrArg (actualNativePullSection f M R) ha).trans
        (actualNativePullSection_restrict f M (homOfLE hR) s))
  have h₂ : P.presheaf.map (homOfLE hW).op
      (ambientCompatibleFrameSection P V (restrictedPulledProductFrame f M U V hV a)) =
      actualNativePullSectionLE f M U W (hW.trans hV) s :=
    (congrArg (P.presheaf.map (homOfLE hW).op).hom
      (actual_native_restricted_pulled_frame_value f M U V hV a)).trans
      (actualNativePullSectionLE_restrict_source f M U hV hW s)
  exact h₁.trans h₂.symm

end EPI.ActualNativeRegularProductPullback
