import EPIActualNativePulledIdealPowerSumAllFrames
/-! Exact named target exponent for the already strict all-frame
sum comparison; substitute the integer index before any native
power frame computation. In particular (t−2k)+2k=t. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pulled_ideal_power_sum_to_index_on_all_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (n m t : ℕ) (h : n+m=t) :
    ∃ e : siteTensor ((pullback f).obj (I^n).sheaf) ((pullback f).obj (I^m).sheaf) ≅
        (pullback f).obj (I^t).sheaf,
      ∀ (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z) (hU : I.ideal U=Ideal.span {z}),
        e.hom.app (f⁻¹ᵁ U.val)
          (pureSection ((pullback f).obj (I^n).sheaf) ((pullback f).obj (I^m).sheaf) (f⁻¹ᵁ U.val)
            (actualNativePulledIdealPowerGeneratorSection f I U z hz hU n)
            (actualNativePulledIdealPowerGeneratorSection f I U z hz hU m)) =
          actualNativePulledIdealPowerGeneratorSection f I U z hz hU t := by
  subst t
  exact actual_native_pulled_ideal_power_sum_on_all_generator_frames f I hI n m
end EPI.ActualNativeRegularIdealTensorPower
