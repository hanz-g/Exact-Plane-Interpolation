import EPIActualNativeOpenTensorPairFrame
import EPIActualNativeLinearHomFrameOverlapQuotient
import EPIActualOverSiteDirectSubopenFrame

/-! Ambient-frame scalar arithmetic for the literal native site
tensor and Hom. All sections are genuine sections on the same
common open; unit Hom denominators come from actual units. -/
noncomputable section
namespace EPI.ActualNativeAmbientLineFrameTransitions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_tensor_pair_ambient_section_transition
    {X : Scheme.{u}} (M N : X.Modules) {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ M.restrict V₀.ι) (e₁ : O V₁.toScheme ≅ M.restrict V₁.ι)
    (f₀ : O V₀.toScheme ≅ N.restrict V₀.ι) (f₁ : O V₁.toScheme ≅ N.restrict V₁.ι)
    (a b : Γ(X,U))
    (he : M.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection M V₁ e₁) =
      a • M.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection M V₀ e₀))
    (hf : N.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection N V₁ f₁) =
      b • N.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection N V₀ f₀)) :
    (siteTensor M N).presheaf.map (homOfLE h₁).op
      (ambientCompatibleFrameSection (siteTensor M N) V₁ (actualNativeOpenTensorPairFrame M N V₁ e₁ f₁)) =
      (a*b) • (siteTensor M N).presheaf.map (homOfLE h₀).op
        (ambientCompatibleFrameSection (siteTensor M N) V₀ (actualNativeOpenTensorPairFrame M N V₀ e₀ f₀)) := by
  rw [actual_native_open_tensor_pair_frame_is_pure,actual_native_open_tensor_pair_frame_is_pure,
    pureSection_restrict,pureSection_restrict,he,hf,pureSection_smul_smul]

theorem actual_native_frame_map_transition_of_ambient_section_transition
    {X : Scheme.{u}} (M : X.Modules) {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ M.restrict V₀.ι) (e₁ : O V₁.toScheme ≅ M.restrict V₁.ι)
    (r : Γ(X,U))
    (h : M.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection M V₁ e₁) =
      r • M.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection M V₀ e₀)) :
    (restrictNativeFrame M (homOfLE h₁) e₁).hom =
      (O U.toScheme).globalSectionsSmul (U.topIso.inv r) ≫ (restrictNativeFrame M (homOfLE h₀) e₀).hom := by
  rw [over_site_and_direct_native_subopen_frame_eq h₁ M e₁,
    over_site_and_direct_native_subopen_frame_eq h₀ M e₀]
  let a := nativeDirectSubopenFrame h₀ M e₀
  let b := nativeDirectSubopenFrame h₁ M e₁
  have hS : ambientCompatibleFrameSection M U b = r • ambientCompatibleFrameSection M U a :=
    (native_direct_subopen_frame_ambient_section M h₁ e₁).trans
      (h.trans (congrArg (r • ·) (native_direct_subopen_frame_ambient_section M h₀ e₀).symm))
  exact (ambientCompatibleFrameSection_hom M U b).symm.trans
    ((congrArg (frameHom M U) hS).trans
      ((frameHom_scalar_coefficient M U (ambientCompatibleFrameSection M U a) r).trans
        (congrArg ((O U.toScheme).globalSectionsSmul (U.topIso.inv r) ≫ ·)
          (ambientCompatibleFrameSection_hom M U a))))

theorem actual_native_Hom_ambient_section_transition
    {X : Scheme.{u}} (A B : X.Modules) {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ A.restrict V₀.ι) (e₁ : O V₁.toScheme ≅ A.restrict V₁.ι)
    (f₀ : O V₀.toScheme ≅ B.restrict V₀.ι) (f₁ : O V₁.toScheme ≅ B.restrict V₁.ι)
    (a b : (Γ(X,U))ˣ)
    (he : A.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection A V₁ e₁) =
      (↑a : Γ(X,U)) • A.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection A V₀ e₀))
    (hf : B.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection B V₁ f₁) =
      (↑b : Γ(X,U)) • B.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection B V₀ f₀)) :
    (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE h₁).op (nativeLinearHomFrameSection A B V₁ e₁ f₁) =
      (↑(a⁻¹*b) : Γ(X,U)) • (nativeLinearHomModuleSheaf A B).presheaf.map
        (homOfLE h₀).op (nativeLinearHomFrameSection A B V₀ e₀ f₀) := by
  let u := Units.map U.topIso.inv.hom.toMonoidHom a
  let w := Units.map U.topIso.inv.hom.toMonoidHom b
  have hu := actual_native_frame_map_transition_of_ambient_section_transition A h₀ h₁ e₀ e₁ (↑a : Γ(X,U)) he
  have hw := actual_native_frame_map_transition_of_ambient_section_transition B h₀ h₁ f₀ f₁ (↑b : Γ(X,U)) hf
  have hr := native_linearHom_ambient_frame_transition_quotient A B (homOfLE h₀) (homOfLE h₁)
    e₀ e₁ f₀ f₁ u w hu hw
  have hU : U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤)) = (↑(a⁻¹*b) : Γ(X,U)) := by
    change U.topIso.hom (U.topIso.inv (↑a⁻¹ : Γ(X,U)) * U.topIso.inv (↑b : Γ(X,U))) = _
    rw [← map_mul,U.topIso.inv_hom_id_apply,Units.val_mul]
  rw [hU] at hr
  exact hr

end EPI.ActualNativeAmbientLineFrameTransitions
