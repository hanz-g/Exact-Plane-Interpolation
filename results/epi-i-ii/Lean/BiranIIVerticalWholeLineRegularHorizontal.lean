import BiranIIOneFactorPullbackOnFramedOpen
import BiranIIRegularIdealTensorAlongOpenFactor
import BiranIIAttachingCommonFramedOpen

/-! Combine the actual outer line determined by the marked ground arrow with the
inner surviving regular horizontal ideal and the true vertically framed factor. -/
namespace BiranII.VerticalWholeLineRegularHorizontal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.OneFactorPullbackOnFramedOpen BiranII.RegularIdealTensorAlongOpenFactor
open BiranII.AttachingCommonFramedOpen
open EPI.ActualOpenDualFrame EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem vertical_whole_line_of_actual_regular_horizontal_atlas
    {T X Y K : Scheme.{u}} (j : T ⟶ X) (f : X ⟶ Y)
    (p : K ⟶ Y) (κ : T ⟶ K) (hGround : j ≫ f = κ ≫ p)
    (D₀ : Y.Modules) (U : Y.Opens) (pU : K ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (eU : (pullback U.ι).obj D₀ ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (J : X.IdealSheafData) (D : T.IdealSheafData) (hD : J.comap j = D)
    (W : X.Opens) (jW : T ⟶ W.toScheme) (hjW : jW ≫ W.ι = j)
    (hJ : RegularPrincipalAroundEveryPoint (J.comap W.ι)) (hR : RegularPrincipalAroundEveryPoint D)
    (V : X.Modules) (VT : T.Modules) (hV : HasNativeCofinalFrames ((restrictFunctor W.ι).obj V))
    (hVT : HasNativeCofinalFrames VT) (eV : (pullback j).obj V ≅ VT) :
    Nonempty ((pullback j).obj (TauCeti.SheafOfModules.tensorProduct X.sheaf
      ((pullback f).obj D₀) (TauCeti.SheafOfModules.tensorProduct X.sheaf J.sheaf V)) ≅
      TauCeti.SheafOfModules.tensorProduct T.sheaf
        ((pullback κ).obj ((pullback p).obj D₀))
        (TauCeti.SheafOfModules.tensorProduct T.sheaf D.sheaf VT)) := by
  obtain ⟨jO,_,hjO,_,_,⟨eD₀⟩,_⟩ := attaching_arrow_factors_common_framed_open
    j f p κ hGround (⊤ : X.IdealSheafData) (Scheme.IdealSheafData.comap_top j)
      D₀ U pU hpU eU
  let O : X.Opens := (⊤ : X.IdealSheafData).support.compl ⊓ f ⁻¹ᵁ U
  let A := (pullback f).obj D₀
  let M := TauCeti.SheafOfModules.tensorProduct X.sheaf J.sheaf V
  let MT := TauCeti.SheafOfModules.tensorProduct T.sheaf D.sheaf VT
  let Dground := (pullback κ).obj ((pullback p).obj D₀)
  let e₀ := oneFactorPullbackIsoOnFramedOpen j O jO hjO A M eD₀
  have eD : (pullback j).obj A ≅ Dground :=
    (pullbackComp j f).app D₀ ≪≫ (pullbackCongr hGround).app D₀ ≪≫
      ((pullbackComp κ p).app D₀).symm
  obtain ⟨eH⟩ := regular_ideal_tensor_pullback_along_open_factor
    j W jW hjW J D hD hJ hR V VT hV hVT eV
  exact ⟨e₀ ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight T.sheaf (M := (pullback j).obj A) eH ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft T.sheaf (N := MT) eD⟩

end
end BiranII.VerticalWholeLineRegularHorizontal
