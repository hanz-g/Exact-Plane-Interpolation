import EPIActualNativePullbackTensorCofinalIso
import BiranIINativeCofinalSiteTensorFrame

/-! Remove only the genuinely trivialized horizontal middle factor.
The outer original base line and the original first exceptional weighted
factor remain arbitrary and retain their actual pulls. -/
namespace BiranII.NativeStrictSurfaceLineFactors
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualSiteTensorSection BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_strict_surface_line_factors
    {X G Z Y : Scheme.{u}} (j : X ⟶ G) (g : G ⟶ Z) (f : Z ⟶ Y)
    (s : X ⟶ Z) (hs : j ≫ g = s)
    (D₀ : Y.Modules) (H : G.Modules) (V : Z.Modules)
    (hD : HasNativeCofinalFrames D₀) (hH : HasNativeCofinalFrames H)
    (hV : HasNativeCofinalFrames V)
    (eH : (pullback j).obj H ≅ O X) :
    Nonempty ((pullback j).obj
      (siteTensor ((pullback (g ≫ f)).obj D₀) (siteTensor H ((pullback g).obj V))) ≅
      siteTensor ((pullback (s ≫ f)).obj D₀) ((pullback s).obj V)) := by
  let D : G.Modules := (pullback (g ≫ f)).obj D₀
  let W : G.Modules := (pullback g).obj V
  let A : G.Modules := siteTensor H W
  let DR : X.Modules := (pullback j).obj D
  let WR : X.Modules := (pullback j).obj W
  have hDf := pullback_hasNativeCofinalFrames (g ≫ f) D₀ hD
  have hW := pullback_hasNativeCofinalFrames g V hV
  have hA := actual_site_tensor_has_native_cofinal_frames H W hH hW
  obtain ⟨eOuter⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j D A hDf hA
  obtain ⟨eInner⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j H W hH hW
  let eInner' : (pullback j).obj A ≅ WR :=
    eInner ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := WR) eH ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf WR
  have hsf : j ≫ g ≫ f = s ≫ f := (Category.assoc j g f).symm.trans (congrArg (· ≫ f) hs)
  let eD : DR ≅ (pullback (s ≫ f)).obj D₀ :=
    (pullbackComp j (g ≫ f)).app D₀ ≪≫ (pullbackCongr hsf).app D₀
  let eV : WR ≅ (pullback s).obj V :=
    (pullbackComp j g).app V ≪≫ (pullbackCongr hs).app V
  let eR : siteTensor DR ((pullback j).obj A) ≅ siteTensor DR ((pullback s).obj V) :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := DR) (eInner' ≪≫ eV)
  exact ⟨eOuter ≪≫ eR ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
    (N := (pullback s).obj V) eD⟩

end
end BiranII.NativeStrictSurfaceLineFactors
