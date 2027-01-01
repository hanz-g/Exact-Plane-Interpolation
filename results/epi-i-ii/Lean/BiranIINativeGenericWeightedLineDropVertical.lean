import EPIActualNativePullbackTensorCofinalIso
import BiranIISecondNativeWholeLineCofinalFrames
import BiranIINativeIntegralRegularIdealPullback
import BiranIINativeWeightedLineDirectImage
/-! The actual native D₀⊗(H⊗V) line on the true generic pulled family:
the old vertical ideal is unit on that actual image; the horizontal
included ideal becomes the genuine comap, preserving the same D₀
projection and weighted mark. No arbitrary line-bundle replacement. -/
namespace BiranII.NativeGenericWeightedLineDropVertical
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open EPI.ActualNativeRegularIdealPullback
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeIntegralRegularIdealPullback
open BiranII.OffSupportIdealModule BiranII.NativeWeightedLineDirectImage
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_generic_weighted_line_drop_vertical
    {F G T Y Zb : Scheme.{u}} [IsIntegral F]
    (j : F ⟶ G) (p : F ⟶ T) (toY : T ⟶ Y) (fY : G ⟶ Y) (qV : G ⟶ Zb)
    (hD : j ≫ fY = p ≫ toY)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (JH : G.IdealSheafData) (hH : RegularPrincipalAroundEveryPoint JH)
    (JV : Zb.IdealSheafData) (hV : RegularPrincipalAroundEveryPoint JV)
    (hOff : ∃ x : F, j x ∉ JH.support)
    (hVunit : JV.comap (j ≫ qV) = ⊤) :
    let D := (pullback fY).obj D₀
    let V := (pullback qV).obj JV.sheaf
    let H := JH.sheaf
    let M := siteTensor D (siteTensor H V)
    Nonempty ((pullback j).obj M ≅
      siteTensor ((pullback p).obj ((pullback toY).obj D₀)) (JH.comap j).sheaf) := by
  intro D V H M
  have hDf : HasNativeCofinalFrames D := pullback_hasNativeCofinalFrames fY D₀ hD₀
  have hVf : HasNativeCofinalFrames V :=
    pullback_hasNativeCofinalFrames qV JV.sheaf (ideal_hasNativeCofinalFrames JV hV)
  have hHf : HasNativeCofinalFrames H := ideal_hasNativeCofinalFrames JH hH
  have hHV : HasNativeCofinalFrames (siteTensor H V) :=
    actual_site_tensor_has_native_cofinal_frames H V hHf hVf
  obtain ⟨eM⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j D (siteTensor H V) hDf hHV
  obtain ⟨eHV⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j H V hHf hVf
  obtain ⟨eH,_heH⟩ := actual_native_integral_regular_ideal_pullback j JH hH hOff
  let eV : (pullback j).obj V ≅ SheafOfModules.unit F.ringCatSheaf :=
    (pullbackComp j qV).app JV.sheaf ≪≫ actual_off_support_ideal_module_pullback_unit JV (j ≫ qV) hVunit
  let eD : (pullback j).obj D ≅ (pullback p).obj ((pullback toY).obj D₀) :=
    (pullbackComp j fY).app D₀ ≪≫ (pullbackCongr hD).app D₀ ≪≫ ((pullbackComp p toY).app D₀).symm
  let eInner : (pullback j).obj (siteTensor H V) ≅ (JH.comap j).sheaf :=
    eHV ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft F.sheaf (N := (pullback j).obj V) eH ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight F.sheaf (M := (JH.comap j).sheaf) eV ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoRight F.sheaf (JH.comap j).sheaf
  exact ⟨eM ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft F.sheaf
      (N := (pullback j).obj (siteTensor H V)) eD ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight F.sheaf
      (M := (pullback p).obj ((pullback toY).obj D₀)) eInner⟩

end
end BiranII.NativeGenericWeightedLineDropVertical
