import EPIActualNativePulledIdealPowerSumAllFrames
import EPIActualNativePulledIncludedFrameAllOpens

/-! The ZERO power of a real Cartier ideal has the genuine unit
frame after arbitrary pullback. Every regular local generator z
gives the same literal z^0 native power generator. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeGlobalRegularPrincipalIdealIso EPI.ActualPrincipalSpecialization
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualOpenModuleFrame
open EPI.ActualNativePulledFrameUnit EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pulled_ideal_zero_power_generator_all_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ∃ e : O X ≅ (pullback f).obj (I^0).sheaf,
      ∀ (U : Y.affineOpens) (z : Γ(Y,U.val)) (hz : IsRegular z) (hU : I.ideal U=Ideal.span {z}),
        e.hom.app (f⁻¹ᵁ U.val) (1 : Γ(X,f⁻¹ᵁ U.val)) =
          actualNativePulledIdealPowerGeneratorSection f I U z hz hU 0 := by
  obtain ⟨e₀,he₀⟩ := exists_actual_native_regular_global_principal_ideal_iso (I^0) (1 : Γ(Y,⊤))
    (fun V => by rw [map_one]; exact isRegular_one)
    (fun A => by
      change (I.ideal A)^0 = _
      rw [pow_zero,map_one,Ideal.one_eq_top]
      exact (Ideal.span_singleton_one (α := Γ(Y,A.val))).symm)
  let F := pullback f
  refine ⟨(pullbackUnitIso f).symm ≪≫ F.mapIso e₀,?_⟩
  intro U z hz hU
  let V := f⁻¹ᵁ U.val
  let a := actualNativeIdealPowerGeneratorFrame I U z hz hU 0
  let s := ambientCompatibleFrameSection (I^0).sheaf U.val a
  have hY : e₀.hom.app U.val (1 : Γ(Y,U.val)) = s := by
    apply (I^0).sheafι_app_injective U.val
    have h := congrArg (fun n : O Y ⟶ O Y => n.app U.val (1 : Γ(Y,U.val))) he₀
    change (I^0).sheafι.app U.val (e₀.hom.app U.val (1 : Γ(Y,U.val))) = _ at h
    have h1 : ((O Y).globalSectionsSmul (1 : Γ(Y,⊤))).app U.val (1 : Γ(Y,U.val)) =
        (1 : Γ(Y,U.val)) :=
      (native_scalar_app_eq_smul (O Y) (1 : Γ(Y,⊤)) U.val (1 : Γ(Y,U.val))).trans
        ((mul_one (Y.presheaf.map U.val.leTop.op (1 : Γ(Y,⊤)))).trans
          (map_one (Y.presheaf.map U.val.leTop.op).hom))
    exact (h.trans h1).trans
      ((actual_native_ideal_power_generator_frame_included_value I U z hz hU 0).trans (pow_zero z)).symm
  have hUnit : (pullbackUnitIso f).inv.app V (1 : Γ(X,V)) = actualNativePullSection f (O Y) U.val
      (1 : Γ(Y,U.val)) := by
    apply (ConcreteCategory.bijective_of_isIso ((pullbackUnitIso f).hom.app V)).injective
    have h := congrArg (fun n : O X ⟶ O X => n.app V (1 : Γ(X,V))) (pullbackUnitIso f).inv_hom_id
    exact h.trans (((map_one (f.app U.val).hom).symm).trans
      (actual_native_pullback_unit_on_all_open_sections f U.val (1 : Γ(Y,U.val))).symm)
  change (F.map e₀.hom).app V ((pullbackUnitIso f).inv.app V (1 : Γ(X,V))) = _
  rw [hUnit]
  exact (actual_native_pull_section_map f e₀.hom U.val (1 : Γ(Y,U.val))).trans
    ((congrArg (actualNativePullSection f (I^0).sheaf U.val) hY).trans
      (actual_pullback_open_frame_ambient_section f U.val (I^0).sheaf a).symm)

end EPI.ActualNativeRegularIdealTensorPower
