import BiranIINativeProjectionFormulaFramed
import BiranIINativeIdealDirectImage

/-! The actual native weighted line direct image, compared with the
actual base line times the actual contracted ideal. The inverse of
the canonical projection formula arrow is used, not a chosen
coordinate-only section map. -/
namespace BiranII.NativeWeightedLineDirectImage
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeProjectionFormulaArrow BiranII.NativeProjectionFormulaFramed
open BiranII.NativeIdealDirectImage
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_weighted_line_direct_image
    {X Y : Scheme.{u}} (p : X ⟶ Y) (V : Y.Modules)
    (H : X.IdealSheafData) (K : Y.IdealSheafData) (L : X.Modules)
    (hV : HasNativeCofinalFrames V)
    (eL : L ≅ siteTensor ((pullback p).obj V) H.sheaf)
    (eH : (pushforward p).obj H.sheaf ≅ K.sheaf) :
    Nonempty ((pushforward p).obj L ≅ siteTensor V K.sheaf) := by
  let g := nativeProjectionFormulaArrow p V H.sheaf
  let _ : IsIso g := actual_native_projection_formula_isIso p V H.sheaf hV
  let e1 : (pushforward p).obj L ≅
      (pushforward p).obj (siteTensor ((pullback p).obj V) H.sheaf) :=
    (pushforward p).mapIso eL
  let e2 : (pushforward p).obj (siteTensor ((pullback p).obj V) H.sheaf) ≅
      siteTensor V ((pushforward p).obj H.sheaf) := (asIso g).symm
  let e3 : siteTensor V ((pushforward p).obj H.sheaf) ≅ siteTensor V K.sheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := V) eH
  exact ⟨e1 ≪≫ e2 ≪≫ e3⟩

end
end BiranII.NativeWeightedLineDirectImage
