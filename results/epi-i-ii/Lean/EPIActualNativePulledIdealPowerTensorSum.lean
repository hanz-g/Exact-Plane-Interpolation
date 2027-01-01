import EPIActualNativeRegularIdealTensorPowerPullback

/-! Tensor products of two actual pulled powers of the same
regular ideal retain the native product-power module after any
actual scheme pullback. Also transport finite native tensor powers
through given module isomorphisms. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeFrameTransport EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeRegularIdealProductSameInsertion EPI.ActualNativeSiteTensorTrivialFactors
open EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

def nativeSiteTensorPowerCongr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    (n : ℕ) → nativeSiteTensorPower X M n ≅ nativeSiteTensorPower X N n
  | 0 => Iso.refl _
  | n+1 =>
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
      (N := M) (nativeSiteTensorPowerCongr e n) ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
      (M := nativeSiteTensorPower X N n) e

theorem actual_native_pulled_regular_ideal_powers_tensor_sum
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (a b : ℕ) :
    Nonempty (siteTensor ((pullback f).obj (I^a).sheaf) ((pullback f).obj (I^b).sheaf) ≅
      (pullback f).obj (I^(a+b)).sheaf) := by
  have hA := regular_principal_atlas_pow I hI a
  have hB := regular_principal_atlas_pow I hI b
  obtain ⟨e,_⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso (I^a) (I^b) hA hB
  obtain ⟨g⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames f (I^a).sheaf (I^b).sheaf
    (ideal_hasNativeCofinalFrames (I^a) hA) (ideal_hasNativeCofinalFrames (I^b) hB)
  exact ⟨g.symm ≪≫ (pullback f).mapIso (e ≪≫
    eqToIso (congrArg (fun L : Y.IdealSheafData => L.sheaf) (pow_add I a b).symm))⟩

end EPI.ActualNativeRegularIdealTensorPower
