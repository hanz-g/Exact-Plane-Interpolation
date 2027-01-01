import BiranIINativeCofinalSiteTensorFrame

/-! Cofinal frames of the same actual selected whole line are obtained
from its genuine D0/H/V factor comparison. In particular the off-center
local lifting argument uses the actual line being pushed forward. -/
namespace BiranII.NativeSelectedThreeFactorFrames
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem frames_of_iso {X : Scheme.{u}} {A B : X.Modules}
    (e : A ≅ B) (hB : HasNativeCofinalFrames B) : HasNativeCofinalFrames A := by
  intro U x hx
  obtain ⟨V,hVU,hxV,⟨q⟩⟩ := hB U x hx
  exact ⟨V,hVU,hxV,⟨q ≪≫ (restrictFunctor V.ι).mapIso e.symm⟩⟩

theorem actual_native_selected_three_factor_frames
    {X Y S P : Scheme.{u}} (b : X ⟶ Y) (d : Y ⟶ S) (w : Y ⟶ P)
    (D : S.Modules) (H L : Y.Modules) (T : P.Modules) (M : X.Modules)
    (hD : HasNativeCofinalFrames D) (hH : HasNativeCofinalFrames H)
    (hT : HasNativeCofinalFrames T)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf ((pullback d).obj D)
      (TauCeti.SheafOfModules.tensorProduct Y.sheaf H ((pullback w).obj T)))
    (eM : M ≅ (pullback b).obj L) : HasNativeCofinalFrames M := by
  let A : Y.Modules := (pullback d).obj D
  let V : Y.Modules := (pullback w).obj T
  have hA := pullback_hasNativeCofinalFrames d D hD
  have hV := pullback_hasNativeCofinalFrames w T hT
  have hHV := actual_site_tensor_has_native_cofinal_frames H V hH hV
  have hB := actual_site_tensor_has_native_cofinal_frames A
    (TauCeti.SheafOfModules.tensorProduct Y.sheaf H V) hA hHV
  have hL := frames_of_iso eL hB
  exact frames_of_iso eM (pullback_hasNativeCofinalFrames b L hL)

end
end BiranII.NativeSelectedThreeFactorFrames
