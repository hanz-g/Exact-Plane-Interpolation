import EPIActualNativePulledIdealZeroPowerAllFrames
import EPIActualNativeSiteTensorPowerPureSection

/-! A single comparison of the genuine pulled ideal power with the
literal native repeated tensor carries the exact same generator
to its power on EVERY original affine regular-principal frame.
This includes n=0 and uses no flatness of the pullback. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeSiteTensorTrivialFactors EPI.ActualIdealRegularFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

abbrev actualNativePulledIdealGeneratorSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z) (hU : I.ideal U=Ideal.span {z}) :=
  ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U.val)
    (pullbackOpenFrame f U.val I.sheaf (generatorOpenIso I U z hz.left hU U.val le_rfl))

theorem actual_native_pulled_ideal_tensor_power_on_all_generator_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (n : ℕ) :
    ∃ e : nativeSiteTensorPower X ((pullback f).obj I.sheaf) n ≅ (pullback f).obj (I^n).sheaf,
      ∀ (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z) (hU : I.ideal U=Ideal.span {z}),
        e.hom.app (f⁻¹ᵁ U.val)
          (nativeSiteTensorPowerPureSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U.val)
            (actualNativePulledIdealGeneratorSection f I U z hz hU) n) =
          actualNativePulledIdealPowerGeneratorSection f I U z hz hU n := by
  let F := pullback f
  induction n with
  | zero =>
    exact actual_native_pulled_ideal_zero_power_generator_all_frames f I
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨g,hg⟩ := actual_native_pulled_regular_ideal_product_iso_on_all_frames f
      (I^n) I (I^(n+1)) (regular_principal_atlas_pow I hI n) hI (pow_succ I n)
    let M := F.obj I.sheaf
    let N := nativeSiteTensorPower X M n
    let R := F.obj (I^n).sheaf
    let p := TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := M) e
    refine ⟨p ≪≫ g,?_⟩
    intro U z hz hU
    let a := actualNativeIdealPowerGeneratorFrame I U z hz hU n
    let b := generatorOpenIso I U z hz.left hU U.val le_rfl
    let c := actualNativeIdealPowerGeneratorFrame I U z hz hU (n+1)
    let V := f⁻¹ᵁ U.val
    let s := actualNativePulledIdealGeneratorSection f I U z hz hU
    let t := nativeSiteTensorPowerPureSection M V s n
    let w := actualNativePulledIdealPowerGeneratorSection f I U z hz hU n
    have hb : I.sheafι.app U.val (ambientCompatibleFrameSection I.sheaf U.val b) = z :=
      (congrArg (I.sheafι.app U.val).hom
        (actual_native_generatorOpenIso_ambient_section_eq I U z hz.left hU)).trans
        (I.sheafι_app_sectionMk _ _)
    have hVal :
        let x : Γ(Y,U.val) := (I^n).sheafι.app U.val (ambientCompatibleFrameSection (I^n).sheaf U.val a)
        let y : Γ(Y,U.val) := I.sheafι.app U.val (ambientCompatibleFrameSection I.sheaf U.val b)
        let z' : Γ(Y,U.val) := (I^(n+1)).sheafι.app U.val (ambientCompatibleFrameSection (I^(n+1)).sheaf U.val c)
        x*y=z' := by
      dsimp only
      rw [hb,actual_native_ideal_power_generator_frame_included_value I U z hz hU n,
        actual_native_ideal_power_generator_frame_included_value I U z hz hU (n+1),pow_succ]
    have hG := hg U.val a b c hVal
    have hPure : ambientCompatibleFrameSection (siteTensor R M) V
        (actualNativePullbackTensorTargetFrame f (I^n).sheaf I.sheaf U.val a b) =
          pureSection R M V w s :=
      actual_native_open_tensor_pair_frame_is_pure R M V
        (actualNativePulledIdealPowerGeneratorFrame f I U z hz hU n)
        (pullbackOpenFrame f U.val I.sheaf b)
    have hLeft : Scheme.Modules.Hom.app (X := X) p.hom V (pureSection N M V t s) = pureSection R M V w s :=
      (pureSection_tensorCongrLeft e V t s).trans
        (congrArg (fun x => pureSection R M V x s) (he U z hz hU))
    change g.hom.app V (Scheme.Modules.Hom.app (X := X) p.hom V (pureSection N M V t s)) = _
    exact (congrArg (g.hom.app V).hom hLeft).trans
      ((congrArg (g.hom.app V).hom hPure.symm).trans hG)

end EPI.ActualNativeRegularIdealTensorPower
