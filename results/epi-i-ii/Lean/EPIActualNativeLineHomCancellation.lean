import EPIActualNativeFrameChangeUnit
import EPIActualNativeOpenTensorPairFrame
import EPIActualNativeLinearHomFrameOverlapQuotient
import EPIActualSiteTensorPureFrameTransition
import EPIActualOverSiteDirectSubopenFrame

/-! A common actual line factor cancels in the native local Hom frame
transition on the same literal open. -/
noncomputable section
namespace EPI.ActualNativeLineHomCancellation
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem native_tensor_pair_frame_change_units
    {X : Scheme.{u}} (M N : X.Modules)
    {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (a₀ : O V₀.toScheme ≅ M.restrict V₀.ι) (a₁ : O V₁.toScheme ≅ M.restrict V₁.ι)
    (b₀ : O V₀.toScheme ≅ N.restrict V₀.ι) (b₁ : O V₁.toScheme ≅ N.restrict V₁.ι)
    (u v : (Γ(U.toScheme,⊤))ˣ)
    (ha : (restrictNativeFrame M (homOfLE h₁) a₁).hom =
      (O U.toScheme).globalSectionsSmul (↑u : Γ(U.toScheme,⊤)) ≫
        (restrictNativeFrame M (homOfLE h₀) a₀).hom)
    (hb : (restrictNativeFrame N (homOfLE h₁) b₁).hom =
      (O U.toScheme).globalSectionsSmul (↑v : Γ(U.toScheme,⊤)) ≫
        (restrictNativeFrame N (homOfLE h₀) b₀).hom) :
    (restrictNativeFrame (siteTensor M N) (homOfLE h₁) (actualNativeOpenTensorPairFrame M N V₁ a₁ b₁)).hom =
      (O U.toScheme).globalSectionsSmul (↑(u*v) : Γ(U.toScheme,⊤)) ≫
        (restrictNativeFrame (siteTensor M N) (homOfLE h₀) (actualNativeOpenTensorPairFrame M N V₀ a₀ b₀)).hom := by
  have ha' := ha
  rw [over_site_and_direct_native_subopen_frame_eq h₁ M a₁,over_site_and_direct_native_subopen_frame_eq h₀ M a₀] at ha'
  have hb' := hb
  rw [over_site_and_direct_native_subopen_frame_eq h₁ N b₁,over_site_and_direct_native_subopen_frame_eq h₀ N b₀] at hb'
  have hs := native_direct_subopen_frame_transition_as_ambient_sections M h₀ h₁ a₀ a₁ _ ha'
  have ht := native_direct_subopen_frame_transition_as_ambient_sections N h₀ h₁ b₀ b₁ _ hb'
  let d₀ := actualNativeOpenTensorPairFrame M N V₀ a₀ b₀
  let d₁ := actualNativeOpenTensorPairFrame M N V₁ a₁ b₁
  have h := actual_native_tensor_frame_transition_of_pure_factor_values M N h₀ h₁ d₀ d₁
    (ambientCompatibleFrameSection M V₀ a₀) (ambientCompatibleFrameSection M V₁ a₁)
    (ambientCompatibleFrameSection N V₀ b₀) (ambientCompatibleFrameSection N V₁ b₁)
    (actual_native_open_tensor_pair_frame_is_pure M N V₀ a₀ b₀)
    (actual_native_open_tensor_pair_frame_is_pure M N V₁ a₁ b₁)
    (U.topIso.hom (↑u : Γ(U.toScheme,⊤))) (U.topIso.hom (↑v : Γ(U.toScheme,⊤))) hs ht
  have hR : U.topIso.inv ((U.topIso.hom (↑u : Γ(U.toScheme,⊤))) *
      (U.topIso.hom (↑v : Γ(U.toScheme,⊤)))) = (↑(u*v) : Γ(U.toScheme,⊤)) := by
    rw [← map_mul,U.topIso.hom_inv_id_apply,Units.val_mul]
  rw [hR,← over_site_and_direct_native_subopen_frame_eq h₁ (siteTensor M N) d₁,
    ← over_site_and_direct_native_subopen_frame_eq h₀ (siteTensor M N) d₀] at h
  exact h

abbrev actualNativeTensorHomFrameSection {X : Scheme.{u}} (A B L : X.Modules) (V : X.Opens)
    (a : O V.toScheme ≅ A.restrict V.ι) (b : O V.toScheme ≅ B.restrict V.ι)
    (d : O V.toScheme ≅ L.restrict V.ι) :=
  nativeLinearHomFrameSection (siteTensor A L) (siteTensor B L) V
    (actualNativeOpenTensorPairFrame A L V a d) (actualNativeOpenTensorPairFrame B L V b d)

theorem native_Hom_tensor_same_line_frame_transition
    {X : Scheme.{u}} (A B L : X.Modules)
    {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (a₀ : O V₀.toScheme ≅ A.restrict V₀.ι) (a₁ : O V₁.toScheme ≅ A.restrict V₁.ι)
    (b₀ : O V₀.toScheme ≅ B.restrict V₀.ι) (b₁ : O V₁.toScheme ≅ B.restrict V₁.ι)
    (d₀ : O V₀.toScheme ≅ L.restrict V₀.ι) (d₁ : O V₁.toScheme ≅ L.restrict V₁.ι) :
    ∃ r : Γ(X,U),
      (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE h₁).op
        (nativeLinearHomFrameSection A B V₁ a₁ b₁) =
          r • (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE h₀).op
            (nativeLinearHomFrameSection A B V₀ a₀ b₀) ∧
      (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map (homOfLE h₁).op
        (actualNativeTensorHomFrameSection A B L V₁ a₁ b₁ d₁) =
          r • (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map (homOfLE h₀).op
            (actualNativeTensorHomFrameSection A B L V₀ a₀ b₀ d₀) := by
  obtain ⟨u,hu⟩ := actual_native_frame_change_is_unit
    (restrictNativeFrame A (homOfLE h₀) a₀) (restrictNativeFrame A (homOfLE h₁) a₁)
  obtain ⟨v,hv⟩ := actual_native_frame_change_is_unit
    (restrictNativeFrame B (homOfLE h₀) b₀) (restrictNativeFrame B (homOfLE h₁) b₁)
  obtain ⟨w,hw⟩ := actual_native_frame_change_is_unit
    (restrictNativeFrame L (homOfLE h₀) d₀) (restrictNativeFrame L (homOfLE h₁) d₁)
  have htA := native_tensor_pair_frame_change_units A L h₀ h₁ a₀ a₁ d₀ d₁ u w hu hw
  have htB := native_tensor_pair_frame_change_units B L h₀ h₁ b₀ b₁ d₀ d₁ v w hv hw
  have hRatio : (u*w)⁻¹*(v*w) = u⁻¹*v := by
    calc
      _ = w⁻¹*(u⁻¹*v)*w := by rw [mul_inv_rev]; ac_rfl
      _ = (w⁻¹*w)*(u⁻¹*v) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel,one_mul]
  refine ⟨U.topIso.hom (↑(u⁻¹*v) : Γ(U.toScheme,⊤)),
    native_linearHom_ambient_frame_transition_quotient A B (homOfLE h₀) (homOfLE h₁)
      a₀ a₁ b₀ b₁ u v hu hv,?_⟩
  have h := native_linearHom_ambient_frame_transition_quotient
    (siteTensor A L) (siteTensor B L) (homOfLE h₀) (homOfLE h₁)
    (actualNativeOpenTensorPairFrame A L V₀ a₀ d₀)
    (actualNativeOpenTensorPairFrame A L V₁ a₁ d₁)
    (actualNativeOpenTensorPairFrame B L V₀ b₀ d₀)
    (actualNativeOpenTensorPairFrame B L V₁ b₁ d₁) (u*w) (v*w) htA htB
  rw [hRatio] at h
  exact h

end EPI.ActualNativeLineHomCancellation
