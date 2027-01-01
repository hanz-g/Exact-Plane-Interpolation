import EPIActualNativePulledProductSameInsertionSmallFrameValue

/-! Literal restriction of a previously restricted actual pulled
frame is the exact directly restricted pullback frame. Hence
cofinal refinement of the chosen native physical frame does
not introduce an independent unit. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_restricted_pulled_Frame_nested
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (V T : X.Opens) (hV : V≤f⁻¹ᵁ U) (hT : T≤V)
    (a : O U.toScheme ≅ M.restrict U.ι) :
    nativeDirectSubopenFrame hT ((pullback f).obj M) (restrictedPulledProductFrame f M U V hV a) =
      restrictedPulledProductFrame f M U T (hT.trans hV) a := by
  let P := (pullback f).obj M
  let a₀ := restrictedPulledProductFrame f M U V hV a
  let a₁ := nativeDirectSubopenFrame hT P a₀
  let a₂ := restrictedPulledProductFrame f M U T (hT.trans hV) a
  let s := ambientCompatibleFrameSection M U a
  have h₁ : ambientCompatibleFrameSection P T a₁ =
      P.presheaf.map (homOfLE hT).op (actualNativePullSectionLE f M U V hV s) :=
    (native_direct_subopen_frame_ambient_section P hT a₀).trans
      (congrArg (P.presheaf.map (homOfLE hT).op).hom
        (actual_native_restricted_pulled_frame_value f M U V hV a))
  have h₂ : P.presheaf.map (homOfLE hT).op (actualNativePullSectionLE f M U V hV s) =
      actualNativePullSectionLE f M U T (hT.trans hV) s := by
    change P.presheaf.map (homOfLE hT).op (P.presheaf.map (homOfLE hV).op (actualNativePullSection f M U s)) =
      P.presheaf.map (homOfLE (hT.trans hV)).op (actualNativePullSection f M U s)
    let j₁ : T ⟶ V := homOfLE hT
    let j₂ : V ⟶ f⁻¹ᵁ U := homOfLE hV
    have hj : j₂.op≫j₁.op = (homOfLE (hT.trans hV)).op := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom (P.presheaf.map_comp j₂.op j₁.op)
      (actualNativePullSection f M U s)).symm.trans
      (congrArg (fun j => P.presheaf.map j (actualNativePullSection f M U s)) hj)
  have h : ambientCompatibleFrameSection P T a₁ = ambientCompatibleFrameSection P T a₂ :=
    h₁.trans (h₂.trans (actual_native_restricted_pulled_frame_value f M U T (hT.trans hV) a).symm)
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom P T a₁).symm.trans
    ((congrArg (frameHom P T) h).trans (ambientCompatibleFrameSection_hom P T a₂))

theorem native_direct_subopen_frame_nested
    {X : Scheme.{u}} (M : X.Modules) {U V T : X.Opens} (hV : V≤U) (hT : T≤V)
    (a : O U.toScheme ≅ M.restrict U.ι) :
    nativeDirectSubopenFrame hT M (nativeDirectSubopenFrame hV M a) =
      nativeDirectSubopenFrame (hT.trans hV) M a := by
  let e₀ := nativeDirectSubopenFrame hV M a
  let e₁ := nativeDirectSubopenFrame hT M e₀
  let e₂ := nativeDirectSubopenFrame (hT.trans hV) M a
  let s := ambientCompatibleFrameSection M U a
  let j₁ : T ⟶ V := homOfLE hT
  let j₂ : V ⟶ U := homOfLE hV
  have hj : j₂.op≫j₁.op = (homOfLE (hT.trans hV)).op := Subsingleton.elim _ _
  have h₁ : ambientCompatibleFrameSection M T e₁ = M.presheaf.map j₁.op (M.presheaf.map j₂.op s) :=
    (native_direct_subopen_frame_ambient_section M hT e₀).trans
      (congrArg (M.presheaf.map j₁.op).hom (native_direct_subopen_frame_ambient_section M hV a))
  have h₂ : M.presheaf.map j₁.op (M.presheaf.map j₂.op s) =
      M.presheaf.map (homOfLE (hT.trans hV)).op s :=
    (ConcreteCategory.congr_hom (M.presheaf.map_comp j₂.op j₁.op) s).symm.trans
      (congrArg (fun j => M.presheaf.map j s) hj)
  have h : ambientCompatibleFrameSection M T e₁ = ambientCompatibleFrameSection M T e₂ :=
    h₁.trans (h₂.trans (native_direct_subopen_frame_ambient_section M (hT.trans hV) a).symm)
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom M T e₁).symm.trans
    ((congrArg (frameHom M T) h).trans (ambientCompatibleFrameSection_hom M T e₂))

end EPI.ActualNativeRegularProductPullback
