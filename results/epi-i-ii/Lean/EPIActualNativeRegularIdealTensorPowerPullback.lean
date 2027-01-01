import EPIActualNativeRegularIdealTensorPower
import EPIActualNativePullbackTensorCofinalIso
import BiranIINativeCofinalSiteTensorFrame

/-! Native tensor powers commute with an arbitrary actual pullback
when the given factor has genuine cofinal frames. Applied to a
regular ideal, the right hand side is the pullback of the actual
ideal power module, not the potentially vanishing image ideal. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualNativeSiteTensorTrivialFactors EPI.ActualSiteTensorSection
open BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem nativeSiteTensorPower_hasCofinalFrames {X : Scheme.{u}} (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (n : ℕ) :
    HasNativeCofinalFrames (nativeSiteTensorPower X M n) := by
  induction n with
  | zero =>
    intro U x hx
    exact ⟨U,le_rfl,hx,⟨(restrictUnitIso U.ι).symm⟩⟩
  | succ n ih =>
    exact actual_site_tensor_has_native_cofinal_frames (nativeSiteTensorPower X M n) M ih hM

theorem actual_native_siteTensorPower_pullback_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (hM : HasNativeCofinalFrames M) (n : ℕ) :
    Nonempty ((pullback f).obj (nativeSiteTensorPower Y M n) ≅
      nativeSiteTensorPower X ((pullback f).obj M) n) := by
  induction n with
  | zero => exact ⟨EPI.ActualPullbackOpenFrame.pullbackUnitIso f⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨g⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames f
      (nativeSiteTensorPower Y M n) M (nativeSiteTensorPower_hasCofinalFrames M hM n) hM
    exact ⟨g ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
      (N := (pullback f).obj M) e⟩

theorem actual_native_pullback_of_regular_ideal_power_is_tensor_power
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (n : ℕ) :
    Nonempty ((pullback f).obj (I^n).sheaf ≅
      nativeSiteTensorPower X ((pullback f).obj I.sheaf) n) := by
  obtain ⟨e⟩ := actual_native_regular_ideal_tensor_power_iso I hI n
  obtain ⟨g⟩ := actual_native_siteTensorPower_pullback_iso f I.sheaf
    (ideal_hasNativeCofinalFrames I hI) n
  exact ⟨(pullback f).mapIso e.symm ≪≫ g⟩

end EPI.ActualNativeRegularIdealTensorPower
