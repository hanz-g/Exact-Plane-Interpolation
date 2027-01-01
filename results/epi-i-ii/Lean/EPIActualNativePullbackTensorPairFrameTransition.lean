import EPIActualNativeOpenTensorPairFrame
import EPIActualNativePullbackFrameAmbientSection

/-! A literal scheme pullback of a tensor frame, and the tensor frame
of the two literal pulled factors, have the same scalar on every
actual common preimage. No global monoidal-pullback machinery is
assumed, and no source/target frame is changed. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

abbrev actualNativePullbackTensorSourceFrame
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules) (U : Y.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) (d : O U.toScheme ≅ N.restrict U.ι) :
    O (f ⁻¹ᵁ U).toScheme ≅ ((pullback f).obj (siteTensor M N)).restrict (f ⁻¹ᵁ U).ι :=
  pullbackOpenFrame f U (siteTensor M N) (actualNativeOpenTensorPairFrame M N U e d)

abbrev actualNativePullbackTensorTargetFrame
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules) (U : Y.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) (d : O U.toScheme ≅ N.restrict U.ι) :
    O (f ⁻¹ᵁ U).toScheme ≅ (siteTensor ((pullback f).obj M) ((pullback f).obj N)).restrict (f ⁻¹ᵁ U).ι :=
  actualNativeOpenTensorPairFrame ((pullback f).obj M) ((pullback f).obj N) (f ⁻¹ᵁ U)
    (pullbackOpenFrame f U M e) (pullbackOpenFrame f U N d)

theorem actual_native_pulled_tensor_source_frame_read
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules) (U : Y.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) (d : O U.toScheme ≅ N.restrict U.ι) :
    ambientCompatibleFrameSection ((pullback f).obj (siteTensor M N)) (f ⁻¹ᵁ U)
      (actualNativePullbackTensorSourceFrame f M N U e d) =
      actualNativePullSection f (siteTensor M N) U
        (pureSection M N U (ambientCompatibleFrameSection M U e) (ambientCompatibleFrameSection N U d)) :=
  (actual_pullback_open_frame_ambient_section f U (siteTensor M N)
    (actualNativeOpenTensorPairFrame M N U e d)).trans
    (congrArg (actualNativePullSection f (siteTensor M N) U)
      (actual_native_open_tensor_pair_frame_is_pure M N U e d))

theorem actual_native_pulled_tensor_target_frame_read
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules) (U : Y.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) (d : O U.toScheme ≅ N.restrict U.ι) :
    ambientCompatibleFrameSection (siteTensor ((pullback f).obj M) ((pullback f).obj N)) (f ⁻¹ᵁ U)
      (actualNativePullbackTensorTargetFrame f M N U e d) =
      pureSection ((pullback f).obj M) ((pullback f).obj N) (f ⁻¹ᵁ U)
        (actualNativePullSection f M U (ambientCompatibleFrameSection M U e))
        (actualNativePullSection f N U (ambientCompatibleFrameSection N U d)) :=
  (actual_native_open_tensor_pair_frame_is_pure ((pullback f).obj M) ((pullback f).obj N)
    (f ⁻¹ᵁ U) (pullbackOpenFrame f U M e) (pullbackOpenFrame f U N d)).trans
      (congrArg₂ (pureSection ((pullback f).obj M) ((pullback f).obj N) (f ⁻¹ᵁ U))
        (actual_pullback_open_frame_ambient_section f U M e)
        (actual_pullback_open_frame_ambient_section f U N d))

private theorem native_source_restricted_tensor_frame_read
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (U H : Y.Opens) (h : H ≤ U)
    (e : O U.toScheme ≅ M.restrict U.ι) (d : O U.toScheme ≅ N.restrict U.ι) :
    ((pullback f).obj (siteTensor M N)).presheaf.map (homOfLE (f.preimage_mono h)).op
      (ambientCompatibleFrameSection ((pullback f).obj (siteTensor M N)) (f ⁻¹ᵁ U)
        (actualNativePullbackTensorSourceFrame f M N U e d)) =
      actualNativePullSection f (siteTensor M N) H
        (pureSection M N H (M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M U e))
          (N.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection N U d))) := by
  let j : H ⟶ U := homOfLE h
  let s := ambientCompatibleFrameSection M U e
  let t := ambientCompatibleFrameSection N U d
  exact (congrArg (((pullback f).obj (siteTensor M N)).presheaf.map
    (homOfLE (f.preimage_mono h)).op).hom (actual_native_pulled_tensor_source_frame_read f M N U e d)).trans
    ((actualNativePullSection_restrict f (siteTensor M N) j (pureSection M N U s t)).symm.trans
      (congrArg (actualNativePullSection f (siteTensor M N) H) (pureSection_restrict M N j s t)))

private theorem native_target_restricted_tensor_frame_read
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (U H : Y.Opens) (h : H ≤ U)
    (e : O U.toScheme ≅ M.restrict U.ι) (d : O U.toScheme ≅ N.restrict U.ι) :
    (siteTensor ((pullback f).obj M) ((pullback f).obj N)).presheaf.map
      (homOfLE (f.preimage_mono h)).op
      (ambientCompatibleFrameSection (siteTensor ((pullback f).obj M) ((pullback f).obj N)) (f ⁻¹ᵁ U)
        (actualNativePullbackTensorTargetFrame f M N U e d)) =
      pureSection ((pullback f).obj M) ((pullback f).obj N) (f ⁻¹ᵁ H)
        (actualNativePullSection f M H (M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M U e)))
        (actualNativePullSection f N H (N.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection N U d))) := by
  let A := (pullback f).obj M
  let B := (pullback f).obj N
  let j : H ⟶ U := homOfLE h
  let i : f ⁻¹ᵁ H ⟶ f ⁻¹ᵁ U := homOfLE (f.preimage_mono h)
  let s := ambientCompatibleFrameSection M U e
  let t := ambientCompatibleFrameSection N U d
  exact (congrArg ((siteTensor A B).presheaf.map i.op).hom
    (actual_native_pulled_tensor_target_frame_read f M N U e d)).trans
      ((pureSection_restrict A B i (actualNativePullSection f M U s) (actualNativePullSection f N U t)).trans
        (congrArg₂ (pureSection A B (f ⁻¹ᵁ H))
          (actualNativePullSection_restrict f M j s).symm (actualNativePullSection_restrict f N j t).symm))

theorem actual_native_pulled_tensor_frame_transitions_agree
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (U₀ U₁ H : Y.Opens) (h₀ : H ≤ U₀) (h₁ : H ≤ U₁)
    (e₀ : O U₀.toScheme ≅ M.restrict U₀.ι) (d₀ : O U₀.toScheme ≅ N.restrict U₀.ι)
    (e₁ : O U₁.toScheme ≅ M.restrict U₁.ι) (d₁ : O U₁.toScheme ≅ N.restrict U₁.ι)
    (a b : Γ(Y,H))
    (hM : M.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection M U₁ e₁) =
      a • M.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection M U₀ e₀))
    (hN : N.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection N U₁ d₁) =
      b • N.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection N U₀ d₀)) :
    let A := (pullback f).obj (siteTensor M N)
    let B := siteTensor ((pullback f).obj M) ((pullback f).obj N)
    let l := homOfLE (f.preimage_mono h₀)
    let r := homOfLE (f.preimage_mono h₁)
    let z := f.app H (a*b)
    A.presheaf.map r.op (ambientCompatibleFrameSection A (f ⁻¹ᵁ U₁)
      (actualNativePullbackTensorSourceFrame f M N U₁ e₁ d₁)) =
      z • A.presheaf.map l.op (ambientCompatibleFrameSection A (f ⁻¹ᵁ U₀)
        (actualNativePullbackTensorSourceFrame f M N U₀ e₀ d₀)) ∧
    B.presheaf.map r.op (ambientCompatibleFrameSection B (f ⁻¹ᵁ U₁)
      (actualNativePullbackTensorTargetFrame f M N U₁ e₁ d₁)) =
      z • B.presheaf.map l.op (ambientCompatibleFrameSection B (f ⁻¹ᵁ U₀)
        (actualNativePullbackTensorTargetFrame f M N U₀ e₀ d₀)) := by
  let s₀ := M.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection M U₀ e₀)
  let s₁ := M.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection M U₁ e₁)
  let t₀ := N.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection N U₀ d₀)
  let t₁ := N.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection N U₁ d₁)
  let A := (pullback f).obj M
  let B := (pullback f).obj N
  let V := f ⁻¹ᵁ H
  let z := f.app H (a*b)
  have hPure : pureSection M N H s₁ t₁ = (a*b) • pureSection M N H s₀ t₀ :=
    (congrArg₂ (pureSection M N H) hM hN).trans (pureSection_smul_smul M N H a b s₀ t₀)
  have hSrc : actualNativePullSection f (siteTensor M N) H (pureSection M N H s₁ t₁) =
      z • actualNativePullSection f (siteTensor M N) H (pureSection M N H s₀ t₀) :=
    (congrArg (actualNativePullSection f (siteTensor M N) H) hPure).trans
      (actualNativePullSection_mul f (siteTensor M N) H (a*b) (pureSection M N H s₀ t₀))
  have hs : actualNativePullSection f M H s₁ = f.app H a • actualNativePullSection f M H s₀ :=
    (congrArg (actualNativePullSection f M H) hM).trans (actualNativePullSection_mul f M H a s₀)
  have ht : actualNativePullSection f N H t₁ = f.app H b • actualNativePullSection f N H t₀ :=
    (congrArg (actualNativePullSection f N H) hN).trans (actualNativePullSection_mul f N H b t₀)
  have hTar : pureSection A B V (actualNativePullSection f M H s₁) (actualNativePullSection f N H t₁) =
      z • pureSection A B V (actualNativePullSection f M H s₀) (actualNativePullSection f N H t₀) :=
    (congrArg₂ (pureSection A B V) hs ht).trans
      ((pureSection_smul_smul A B V (f.app H a) (f.app H b) _ _).trans
        (congrArg (fun r : Γ(X,V) => r • pureSection A B V
          (actualNativePullSection f M H s₀) (actualNativePullSection f N H t₀))
          (map_mul (f.app H).hom a b).symm))
  exact ⟨(native_source_restricted_tensor_frame_read f M N U₁ H h₁ e₁ d₁).trans
      (hSrc.trans (congrArg (z • ·) (native_source_restricted_tensor_frame_read f M N U₀ H h₀ e₀ d₀).symm)),
    (native_target_restricted_tensor_frame_read f M N U₁ H h₁ e₁ d₁).trans
      (hTar.trans (congrArg (z • ·) (native_target_restricted_tensor_frame_read f M N U₀ H h₀ e₀ d₀).symm))⟩

end EPI.ActualSiteTensorSection
