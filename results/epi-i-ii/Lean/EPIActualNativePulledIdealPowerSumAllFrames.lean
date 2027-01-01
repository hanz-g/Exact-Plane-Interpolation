import EPIActualNativePulledIdealProductAllFrames
import EPIActualNativeIdealPowerGeneratorFrame
import EPIActualNativeRegularIdealTensorPower

/-! Exact all-frame tensor sum of two powers of the SAME actual
regular ideal under arbitrary actual pullback. Inputs are the
literal native original z^n and z^m generator sections. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

abbrev actualNativePulledIdealPowerGeneratorFrame
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z)
    (hU : I.ideal U=Ideal.span {z}) (n : ℕ) :=
  pullbackOpenFrame f U.val (I^n).sheaf (actualNativeIdealPowerGeneratorFrame I U z hz hU n)

abbrev actualNativePulledIdealPowerGeneratorSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z)
    (hU : I.ideal U=Ideal.span {z}) (n : ℕ) :=
  ambientCompatibleFrameSection ((pullback f).obj (I^n).sheaf) (f⁻¹ᵁ U.val)
    (actualNativePulledIdealPowerGeneratorFrame f I U z hz hU n)

theorem actual_native_pulled_ideal_power_sum_on_all_generator_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (n m : ℕ) :
    ∃ e : siteTensor ((pullback f).obj (I^n).sheaf) ((pullback f).obj (I^m).sheaf) ≅
        (pullback f).obj (I^(n+m)).sheaf,
      ∀ (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z) (hU : I.ideal U=Ideal.span {z}),
        e.hom.app (f⁻¹ᵁ U.val)
          (pureSection ((pullback f).obj (I^n).sheaf) ((pullback f).obj (I^m).sheaf) (f⁻¹ᵁ U.val)
            (actualNativePulledIdealPowerGeneratorSection f I U z hz hU n)
            (actualNativePulledIdealPowerGeneratorSection f I U z hz hU m)) =
          actualNativePulledIdealPowerGeneratorSection f I U z hz hU (n+m) := by
  obtain ⟨e,he⟩ := actual_native_pulled_regular_ideal_product_iso_on_all_frames f
    (I^n) (I^m) (I^(n+m)) (regular_principal_atlas_pow I hI n)
    (regular_principal_atlas_pow I hI m) (pow_add I n m)
  refine ⟨e,?_⟩
  intro U z hz hU
  let a := actualNativeIdealPowerGeneratorFrame I U z hz hU n
  let b := actualNativeIdealPowerGeneratorFrame I U z hz hU m
  let c := actualNativeIdealPowerGeneratorFrame I U z hz hU (n+m)
  let x : Γ(Y,U.val) := (I^n).sheafι.app U.val (ambientCompatibleFrameSection (I^n).sheaf U.val a)
  let y : Γ(Y,U.val) := (I^m).sheafι.app U.val (ambientCompatibleFrameSection (I^m).sheaf U.val b)
  let w : Γ(Y,U.val) := (I^(n+m)).sheafι.app U.val (ambientCompatibleFrameSection (I^(n+m)).sheaf U.val c)
  have hx : x=z^n := actual_native_ideal_power_generator_frame_included_value I U z hz hU n
  have hy : y=z^m := actual_native_ideal_power_generator_frame_included_value I U z hz hU m
  have hw : w=z^(n+m) := actual_native_ideal_power_generator_frame_included_value I U z hz hU (n+m)
  have hVal : x*y=w := by rw [hx,hy,hw,pow_add]
  have h := he U.val a b c hVal
  have hPure := actual_native_open_tensor_pair_frame_is_pure
    ((pullback f).obj (I^n).sheaf) ((pullback f).obj (I^m).sheaf) (f⁻¹ᵁ U.val)
    (actualNativePulledIdealPowerGeneratorFrame f I U z hz hU n)
    (actualNativePulledIdealPowerGeneratorFrame f I U z hz hU m)
  exact (congrArg (e.hom.app (f⁻¹ᵁ U.val)).hom hPure.symm).trans h

end EPI.ActualNativeRegularIdealTensorPower
