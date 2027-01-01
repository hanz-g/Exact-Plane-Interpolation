import EPIActualNativeRegularNormalProductAllFrames

/-! Pull back one actual global unit-to-tensor frame, with the exact
frame evaluation on every preimage open. This isolates the common
map-composition calculation already used by the strict generic normal
product, so the original E_i component can reuse the same normalization. -/
noncomputable section
namespace EPI.ActualNativeRegularProductNormalLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualOpenModuleFrame EPI.ActualNativeFrameTransport
open EPI.ActualNativePulledFrameUnit EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_pullback_unit_tensor_frame_all_values
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (hM : HasNativeCofinalFrames M) (hN : HasNativeCofinalFrames N)
    (eY : O Y ≅ siteTensor M N) :
    ∃ e : O X ≅ siteTensor ((pullback f).obj M) ((pullback f).obj N),
      ∀ (U : Y.Opens) (a : O U.toScheme ≅ M.restrict U.ι)
        (b : O U.toScheme ≅ N.restrict U.ι),
        eY.hom.app U (1 : Γ(Y,U)) =
          ambientCompatibleFrameSection (siteTensor M N) U (actualNativeOpenTensorPairFrame M N U a b) →
        e.hom.app (f ⁻¹ᵁ U) (1 : Γ(X,f ⁻¹ᵁ U)) =
          ambientCompatibleFrameSection (siteTensor ((pullback f).obj M) ((pullback f).obj N))
            (f ⁻¹ᵁ U) (actualNativePullbackTensorTargetFrame f M N U a b) := by
  obtain ⟨eF,heF⟩ := actual_native_pullback_tensor_iso_on_all_frames f M N hM hN
  let P := pullback f
  let e : O X ≅ siteTensor (P.obj M) (P.obj N) :=
    (pullbackUnitIso f).symm ≪≫ P.mapIso eY ≪≫ eF
  refine ⟨e,?_⟩
  intro U a b hY
  let V := f ⁻¹ᵁ U
  let bY := actualNativeOpenTensorPairFrame M N U a b
  let tX := ambientCompatibleFrameSection (siteTensor (P.obj M) (P.obj N)) V
    (actualNativePullbackTensorTargetFrame f M N U a b)
  let uX := ambientCompatibleFrameSection (P.obj (siteTensor M N)) V
    (actualNativePullbackTensorSourceFrame f M N U a b)
  have hUnit : (pullbackUnitIso f).inv.app V (1 : Γ(X,V)) =
      actualNativePullSection f (O Y) U (1 : Γ(Y,U)) := by
    apply (ConcreteCategory.bijective_of_isIso ((pullbackUnitIso f).hom.app V)).injective
    have he : (pullbackUnitIso f).hom.app V
        ((pullbackUnitIso f).inv.app V (1 : Γ(X,V))) = (1 : Γ(X,V)) :=
      congrArg (fun k : O X ⟶ O X => k.app V (1 : Γ(X,V))) (pullbackUnitIso f).inv_hom_id
    exact he.trans (((map_one (f.app U).hom).symm).trans
      (actual_native_pullback_unit_on_all_open_sections f U (1 : Γ(Y,U))).symm)
  have hPull : (P.map eY.hom).app V ((pullbackUnitIso f).inv.app V (1 : Γ(X,V))) = uX := by
    rw [hUnit]
    have hn := actual_native_pull_section_map f eY.hom U (1 : Γ(Y,U))
    exact hn.trans ((congrArg (actualNativePullSection f (siteTensor M N) U) hY).trans
      (actual_pullback_open_frame_ambient_section f U (siteTensor M N) bY).symm)
  have hF := heF U a b V le_rfl (1 : Γ(X,V))
  have hj : (homOfLE (le_rfl : V ≤ V)).op = 𝟙 (op V) := Subsingleton.elim _ _
  rw [hj,one_smul,one_smul] at hF
  have h₀ : (P.obj (siteTensor M N)).presheaf.map (𝟙 (op V)) uX = uX :=
    ConcreteCategory.congr_hom ((P.obj (siteTensor M N)).presheaf.map_id (op V)) uX
  have h₁ : (siteTensor (P.obj M) (P.obj N)).presheaf.map (𝟙 (op V)) tX = tX :=
    ConcreteCategory.congr_hom ((siteTensor (P.obj M) (P.obj N)).presheaf.map_id (op V)) tX
  have hF' : eF.hom.app V uX = tX :=
    (congrArg (eF.hom.app V).hom h₀.symm).trans (hF.trans h₁)
  change eF.hom.app V ((P.map eY.hom).app V ((pullbackUnitIso f).inv.app V (1 : Γ(X,V)))) = tX
  exact (congrArg (eF.hom.app V).hom hPull).trans hF'

end EPI.ActualNativeRegularProductNormalLine
