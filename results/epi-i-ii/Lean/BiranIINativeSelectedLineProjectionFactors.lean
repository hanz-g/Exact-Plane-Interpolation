import EPIActualNativePullbackTensorCofinalIso
import BiranIINativeSelectedThreeFactorFrames

/-! The genuine chosen selected whole D0/H/V line on one original
vertical component is a pullback of the actual plane factor tensored
with the actual comap of its horizontal weighted ideal. This uses
the existing whole-line comparison, not a new model for that line. -/
namespace BiranII.NativeSelectedLineProjectionFactors
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualSiteTensorSection EPI.ActualPullbackOpenFrame
open BiranII.NativeCofinalSiteTensorFrame BiranII.IdealModuleOpenRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_selected_line_projection_factors
    {X Y Y₀ S P : Scheme.{u}} (b : X ⟶ Y₀) [IsOpenImmersion b]
    (p : X ⟶ Y) (d : Y₀ ⟶ S) (w : Y₀ ⟶ P) (r : Y ⟶ P)
    (hOver : b ≫ w = p ≫ r)
    (D : S.Modules) (H : Y₀.IdealSheafData) (L : Y₀.Modules) (T : P.Modules)
    (hD : HasNativeCofinalFrames D) (hH : HasNativeCofinalFrames H.sheaf)
    (hT : HasNativeCofinalFrames T)
    (e₀ : D ≅ O S)
    (eL : L ≅ siteTensor ((pullback d).obj D)
      (siteTensor H.sheaf ((pullback w).obj T))) :
    Nonempty ((pullback b).obj L ≅
      siteTensor ((pullback p).obj ((pullback r).obj T)) (H.comap b).sheaf) := by
  let A : Y₀.Modules := (pullback d).obj D
  let V : Y₀.Modules := (pullback w).obj T
  let B := siteTensor H.sheaf V
  let AH : X.Modules := (pullback b).obj A
  let HH : X.Modules := (pullback b).obj H.sheaf
  let VH : X.Modules := (pullback b).obj V
  let W : X.Modules := (pullback p).obj ((pullback r).obj T)
  let K : X.Modules := (H.comap b).sheaf
  have hA := pullback_hasNativeCofinalFrames d D hD
  have hV := pullback_hasNativeCofinalFrames w T hT
  have hB := actual_site_tensor_has_native_cofinal_frames H.sheaf V hH hV
  obtain ⟨eOuter⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames b A B hA hB
  obtain ⟨eInner⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames b H.sheaf V hH hV
  let eD : A ≅ O Y₀ := (pullback d).mapIso e₀ ≪≫ pullbackUnitIso d
  let eA : AH ≅ O X := (pullback b).mapIso eD ≪≫ pullbackUnitIso b
  let eH : HH ≅ K := actualIdealOpenPullbackIso H b
  let eV : VH ≅ W :=
    (pullbackComp b w).app T ≪≫ (pullbackCongr hOver).app T ≪≫
      ((pullbackComp p r).app T).symm
  let e1 : (pullback b).obj L ≅ siteTensor AH ((pullback b).obj B) :=
    (pullback b).mapIso eL ≪≫ eOuter
  let e2 : siteTensor AH ((pullback b).obj B) ≅ siteTensor (O X) (siteTensor HH VH) :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := (pullback b).obj B) eA ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := O X) eInner
  let e3 : siteTensor (O X) (siteTensor HH VH) ≅ siteTensor HH VH :=
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf (siteTensor HH VH)
  let e4 : siteTensor HH VH ≅ siteTensor K W :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := VH) eH ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := K) eV
  let e5 : siteTensor K W ≅ siteTensor W K := TauCeti.SheafOfModules.tensorProductComm X.sheaf K W
  exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5⟩

end
end BiranII.NativeSelectedLineProjectionFactors
