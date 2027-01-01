import BiranIINativeCofinalSiteTensorFrame

/-! Actual line from the manuscript D0, the horizontal weighted ideal
on G and the original vertical weighted ideal on the first family.
The output is literally its pullback to the named physical cut. -/
namespace BiranII.SecondNativeWholeLineCofinalFrames
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_second_native_whole_line_cofinal_frames
    {Z G X₁ Y : Scheme.{u}} (j : Z ⟶ G) (g : G ⟶ X₁) (f : G ⟶ Y)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (JH : G.IdealSheafData) (hH : ∀ x : G, ∃ U : G.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(G,U.val), IsRegular a ∧ JH.ideal U = Ideal.span ({a} : Set Γ(G,U.val)))
    (JV : X₁.IdealSheafData) (hV : ∀ x : X₁, ∃ U : X₁.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X₁,U.val), IsRegular a ∧ JV.ideal U = Ideal.span ({a} : Set Γ(X₁,U.val))) :
    let D := (pullback f).obj D₀
    let V := (pullback g).obj JV.sheaf
    let H := JH.sheaf
    let L := TauCeti.SheafOfModules.tensorProduct G.sheaf D
      (TauCeti.SheafOfModules.tensorProduct G.sheaf H V)
    HasNativeCofinalFrames ((pullback j).obj L) := by
  intro D V H L
  have hDf : HasNativeCofinalFrames D := pullback_hasNativeCofinalFrames f D₀ hD₀
  have hVf : HasNativeCofinalFrames V :=
    pullback_hasNativeCofinalFrames g JV.sheaf (ideal_hasNativeCofinalFrames JV hV)
  have hHf : HasNativeCofinalFrames H := ideal_hasNativeCofinalFrames JH hH
  have hHV := actual_site_tensor_has_native_cofinal_frames H V hHf hVf
  have hL : HasNativeCofinalFrames L :=
    actual_site_tensor_has_native_cofinal_frames D
      (TauCeti.SheafOfModules.tensorProduct G.sheaf H V) hDf hHV
  exact pullback_hasNativeCofinalFrames j L hL

end
end BiranII.SecondNativeWholeLineCofinalFrames
