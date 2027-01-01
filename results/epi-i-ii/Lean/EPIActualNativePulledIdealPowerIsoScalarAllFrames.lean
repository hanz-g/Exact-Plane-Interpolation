import EPIActualNativeTensorPowerPureScalar
import EPIActualNativePulledIdealTensorPowerAllFrames

/-! A calibrated isomorphism of two actual pulled regular ideals gives
one isomorphism of their actual pulled powers. It raises the scalar
of each original pair of generator frames to the corresponding power.
There is no base-change regularity or trivialization assumption on f. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pulled_ideal_power_iso_scalar_on_all_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hJ : RegularPrincipalAroundEveryPoint J)
    (e : (pullback f).obj I.sheaf ≅ (pullback f).obj J.sheaf) (n : ℕ) :
    ∃ g : (pullback f).obj (I^n).sheaf ≅ (pullback f).obj (J^n).sheaf,
      ∀ (U : Y.affineOpens) (z w : Γ(Y,U.val)) (hz : IsRegular z) (hw : IsRegular w)
        (hU : I.ideal U=Ideal.span {z}) (hV : J.ideal U=Ideal.span {w})
        (a : Γ(X,f⁻¹ᵁ U.val)),
        e.hom.app (f⁻¹ᵁ U.val) (actualNativePulledIdealGeneratorSection f I U z hz hU) =
          a • actualNativePulledIdealGeneratorSection f J U w hw hV →
        g.hom.app (f⁻¹ᵁ U.val) (actualNativePulledIdealPowerGeneratorSection f I U z hz hU n) =
          a^n • actualNativePulledIdealPowerGeneratorSection f J U w hw hV n := by
  obtain ⟨eI,hI'⟩ := actual_native_pulled_ideal_tensor_power_on_all_generator_frames f I hI n
  obtain ⟨eJ,hJ'⟩ := actual_native_pulled_ideal_tensor_power_on_all_generator_frames f J hJ n
  let q := nativeSiteTensorPowerCongr e n
  refine ⟨eI.symm ≪≫ q ≪≫ eJ,?_⟩
  intro U z w hz hw hU hV a h
  let V := f⁻¹ᵁ U.val
  let M := (pullback f).obj I.sheaf
  let N := (pullback f).obj J.sheaf
  let s := actualNativePulledIdealGeneratorSection f I U z hz hU
  let t := actualNativePulledIdealGeneratorSection f J U w hw hV
  let s' := actualNativePulledIdealPowerGeneratorSection f I U z hz hU n
  let t' := actualNativePulledIdealPowerGeneratorSection f J U w hw hV n
  have hIinv : eI.inv.app V s' = nativeSiteTensorPowerPureSection M V s n := by
    apply (ConcreteCategory.bijective_of_isIso (eI.hom.app V)).injective
    exact (congrArg (fun k : (pullback f).obj (I^n).sheaf ⟶ (pullback f).obj (I^n).sheaf =>
      k.app V s') eI.inv_hom_id).trans (hI' U z hz hU).symm
  have hq := native_site_tensor_power_congr_scalar_on_pure_section e V s t a n h
  change eJ.hom.app V (q.hom.app V (eI.inv.app V s')) = a^n • t'
  rw [hIinv,hq]
  exact (eJ.hom.app_smul (a^n) (nativeSiteTensorPowerPureSection N V t n)).trans
    (congrArg (fun x => a^n • x) (hJ' U w hw hV))

end EPI.ActualNativeRegularIdealTensorPower
