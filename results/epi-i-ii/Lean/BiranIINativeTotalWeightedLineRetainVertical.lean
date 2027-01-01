import BiranIINativeGenericWeightedLineDropVertical
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator

/-! Actual native total line on the same second family. The horizontal
regular ideal is read as the genuine comap on the pulled total;
the original vertical factor is retained in the line Q on its first
total (unlike the formal fraction-fibre unit comparison). The two
actual projection squares supply both pullback identifications. -/
namespace BiranII.NativeTotalWeightedLineRetainVertical
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open EPI.ActualNativeRegularIdealPullback
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeIntegralRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_total_weighted_line_retain_vertical
    {F G T Y Zb : Scheme.{u}} [IsIntegral F]
    (j : F ⟶ G) (p : F ⟶ T) (toY : T ⟶ Y) (fY : G ⟶ Y)
    (qV : G ⟶ Zb) (pZ : T ⟶ Zb)
    (hD : j ≫ fY = p ≫ toY) (hZ : j ≫ qV = p ≫ pZ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (JH : G.IdealSheafData) (hH : RegularPrincipalAroundEveryPoint JH)
    (JV : Zb.IdealSheafData) (hV : RegularPrincipalAroundEveryPoint JV)
    (hOff : ∃ x : F, j x ∉ JH.support) :
    let D := (pullback fY).obj D₀
    let V := (pullback qV).obj JV.sheaf
    let H := JH.sheaf
    let M := siteTensor D (siteTensor H V)
    let Q := siteTensor ((pullback toY).obj D₀) ((pullback pZ).obj JV.sheaf)
    HasNativeCofinalFrames Q ∧ Nonempty ((pullback j).obj M ≅
      siteTensor ((pullback p).obj Q) (JH.comap j).sheaf) := by
  intro D V H M Q
  have hDf : HasNativeCofinalFrames D := pullback_hasNativeCofinalFrames fY D₀ hD₀
  have hVf : HasNativeCofinalFrames V :=
    pullback_hasNativeCofinalFrames qV JV.sheaf (ideal_hasNativeCofinalFrames JV hV)
  have hHf : HasNativeCofinalFrames H := ideal_hasNativeCofinalFrames JH hH
  have hHV : HasNativeCofinalFrames (siteTensor H V) :=
    actual_site_tensor_has_native_cofinal_frames H V hHf hVf
  let D_T := (pullback toY).obj D₀
  let V_T := (pullback pZ).obj JV.sheaf
  have hDT : HasNativeCofinalFrames D_T := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hVT : HasNativeCofinalFrames V_T :=
    pullback_hasNativeCofinalFrames pZ JV.sheaf (ideal_hasNativeCofinalFrames JV hV)
  obtain ⟨eM⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j D (siteTensor H V) hDf hHV
  obtain ⟨eHV⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j H V hHf hVf
  obtain ⟨eH,_heH⟩ := actual_native_integral_regular_ideal_pullback j JH hH hOff
  obtain ⟨eQ⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames p D_T V_T hDT hVT
  let d := (pullback p).obj D_T
  let v := (pullback p).obj V_T
  let h := (JH.comap j).sheaf
  let eD : (pullback j).obj D ≅ d :=
    (pullbackComp j fY).app D₀ ≪≫ (pullbackCongr hD).app D₀ ≪≫
      ((pullbackComp p toY).app D₀).symm
  let eV : (pullback j).obj V ≅ v :=
    (pullbackComp j qV).app JV.sheaf ≪≫ (pullbackCongr hZ).app JV.sheaf ≪≫
      ((pullbackComp p pZ).app JV.sheaf).symm
  let eInner : (pullback j).obj (siteTensor H V) ≅ siteTensor v h :=
    eHV ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft F.sheaf (N := (pullback j).obj V) eH ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight F.sheaf (M := h) eV ≪≫
      TauCeti.SheafOfModules.tensorProductComm F.sheaf h v
  let eOut : (pullback j).obj M ≅ siteTensor d (siteTensor v h) :=
    eM ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft F.sheaf
      (N := (pullback j).obj (siteTensor H V)) eD ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight F.sheaf (M := d) eInner
  refine ⟨actual_site_tensor_has_native_cofinal_frames D_T V_T hDT hVT,?_⟩
  exact ⟨eOut ≪≫ (TauCeti.SheafOfModules.tensorProductAssoc F.sheaf d v h).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft F.sheaf (N := h) eQ.symm⟩

end
end BiranII.NativeTotalWeightedLineRetainVertical
