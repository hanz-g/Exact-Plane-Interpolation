import BiranIINativeCofinalLineOfficialInvertible

/-! The public reverse implication for the actual official line
property. The same local proof was previously internal to the
minus-one cancellation theorem; exposing it removes an unnecessary
cofinal-frame hypothesis in the arbitrary-family matching proof.
The restriction is the already checked native restrictNativeFrame. -/
namespace BiranII.NativeActualInvertibleCofinalFrames
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_genuine_invertible_hasCofinalFrames
    {X : Scheme.{u}} (M : X.Modules)
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    HasNativeCofinalFrames M := by
  obtain ⟨ι,W,hW,e⟩ := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
    (X := X) (M := M)).mp hM
  intro U x hx
  have hmem : x ∈ ⨆ i, W i := hW.iSup_eq_top.ge (Opens.mem_top x)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hmem
  obtain ⟨ei⟩ := e i
  exact ⟨W i ⊓ U,inf_le_right,⟨hi,hx⟩,⟨restrictNativeFrame M (homOfLE inf_le_left) ei⟩⟩

theorem actual_native_genuine_invertible_iff_cofinal_frames
    {X : Scheme.{u}} (M : X.Modules) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M ↔ HasNativeCofinalFrames M :=
  ⟨actual_native_genuine_invertible_hasCofinalFrames M,actual_native_cofinal_line_isInvertible M⟩

end
end BiranII.NativeActualInvertibleCofinalFrames
