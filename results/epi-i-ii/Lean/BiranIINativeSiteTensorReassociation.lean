import BiranIINativeSiteTensorSwapLastIso

/-! Reassociate the tensor product on cofinally framed line modules using symmetry and the
isomorphism that exchanges the last factors. -/
namespace BiranII.NativeSiteTensorReassociation
open CategoryTheory AlgebraicGeometry
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeSiteTensorSwapLastIso
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_site_tensor_assoc_of_cofinal_frames
    {X : Scheme.{u}} (A B C : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    (hC : HasNativeCofinalFrames C) :
    Nonempty (siteTensor (siteTensor A B) C ≅ siteTensor A (siteTensor B C)) := by
  obtain ⟨e⟩ := actual_native_site_tensor_swap_last_iso_of_cofinal_frames B A C hB hA hC
  let c₁ : siteTensor A B ≅ siteTensor B A :=
    TauCeti.SheafOfModules.tensorProductComm X.sheaf A B
  let c₂ : siteTensor (siteTensor B C) A ≅ siteTensor A (siteTensor B C) :=
    TauCeti.SheafOfModules.tensorProductComm X.sheaf (siteTensor B C) A
  exact ⟨(TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := C) c₁) ≪≫ e ≪≫ c₂⟩

end
end BiranII.NativeSiteTensorReassociation
