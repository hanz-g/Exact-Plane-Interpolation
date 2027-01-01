import BiranIINativeSiteTensorSwapLastCover

namespace BiranII.NativeSiteTensorSwapLastIso
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeSiteTensorSwapLastCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_site_tensor_swap_last_iso_of_cofinal_frames
    {X : Scheme.{u}} (A B C : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    (hC : HasNativeCofinalFrames C) :
    Nonempty (siteTensor (siteTensor A B) C ≅ siteTensor (siteTensor A C) B) := by
  have h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (O U.toScheme ≅ A.restrict U.ι) ∧
      Nonempty (O U.toScheme ≅ B.restrict U.ι) ∧
      Nonempty (O U.toScheme ≅ C.restrict U.ι) := by
    intro x
    obtain ⟨U,_,hx,⟨e⟩⟩ := hA ⊤ x (Opens.mem_top x)
    obtain ⟨V,hV,hx',⟨f⟩⟩ := hB U x hx
    obtain ⟨W,hW,hx'',⟨g⟩⟩ := hC V x hx'
    exact ⟨W,hx'',⟨restrictNativeFrame A (homOfLE (hW.trans hV)) e⟩,
      ⟨restrictNativeFrame B (homOfLE hW) f⟩,⟨g⟩⟩
  classical
  choose U hx hE hF hG using h
  let e := fun x => Classical.choice (hE x)
  let f := fun x => Classical.choice (hF x)
  let g := fun x => Classical.choice (hG x)
  have hCover : (⨆ x,U x) = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩
  exact ⟨actualNativeSiteTensorSwapLastCoverIso A B C U e f g hCover⟩

end
end BiranII.NativeSiteTensorSwapLastIso
