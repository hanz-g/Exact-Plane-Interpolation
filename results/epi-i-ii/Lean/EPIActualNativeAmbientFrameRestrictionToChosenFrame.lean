import EPIActualNativeAmbientLineFrameTransitions
import EPIActualNativePullbackFrameAmbientSection

/-! Read a frame restricted to a smaller open as a scalar multiple
of the chosen smaller-open frame. This scalar formula commutes with
native pullback, pure site tensor, and native linear Hom. -/
noncomputable section
namespace EPI.ActualNativeAmbientFrameRestrictionToChosenFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPI.ActualNativeAmbientLineFrameTransitions
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pulled_frame_ambient_restriction_to_chosen
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U V : Y.Opens} (h : U ≤ V)
    (e₀ : O U.toScheme ≅ M.restrict U.ι) (e₁ : O V.toScheme ≅ M.restrict V.ι)
    (r : Γ(Y,U))
    (hr : M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M V e₁) =
      r • ambientCompatibleFrameSection M U e₀) :
    ((pullback f).obj M).presheaf.map ((Opens.map f.base).map (homOfLE h)).op
      (ambientCompatibleFrameSection ((pullback f).obj M) (f ⁻¹ᵁ V) (pullbackOpenFrame f V M e₁)) =
      f.app U r • ambientCompatibleFrameSection ((pullback f).obj M) (f ⁻¹ᵁ U) (pullbackOpenFrame f U M e₀) := by
  rw [actual_pullback_open_frame_ambient_section,← actualNativePullSection_restrict,hr,
    actualNativePullSection_mul,← actual_pullback_open_frame_ambient_section]

theorem actual_native_tensor_frame_ambient_restriction_to_chosen
    {X : Scheme.{u}} (M N : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (a₀ : O U.toScheme ≅ M.restrict U.ι) (a₁ : O V.toScheme ≅ M.restrict V.ι)
    (b₀ : O U.toScheme ≅ N.restrict U.ι) (b₁ : O V.toScheme ≅ N.restrict V.ι)
    (r s : Γ(X,U))
    (ha : M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M V a₁) =
      r • ambientCompatibleFrameSection M U a₀)
    (hb : N.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection N V b₁) =
      s • ambientCompatibleFrameSection N U b₀) :
    (siteTensor M N).presheaf.map (homOfLE h).op
      (ambientCompatibleFrameSection (siteTensor M N) V (actualNativeOpenTensorPairFrame M N V a₁ b₁)) =
      (r*s) • ambientCompatibleFrameSection (siteTensor M N) U
        (actualNativeOpenTensorPairFrame M N U a₀ b₀) := by
  rw [actual_native_open_tensor_pair_frame_is_pure,pureSection_restrict,ha,hb,
    pureSection_smul_smul,← actual_native_open_tensor_pair_frame_is_pure]

private theorem native_section_identity_restriction {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    M.presheaf.map (homOfLE (le_rfl : U ≤ U)).op s = s := by
  have hi : homOfLE (le_rfl : U ≤ U) = 𝟙 U := Subsingleton.elim _ _
  rw [hi,op_id]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) s

theorem actual_native_Hom_frame_ambient_restriction_to_chosen
    {X : Scheme.{u}} (A B : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (a₀ : O U.toScheme ≅ A.restrict U.ι) (a₁ : O V.toScheme ≅ A.restrict V.ι)
    (b₀ : O U.toScheme ≅ B.restrict U.ι) (b₁ : O V.toScheme ≅ B.restrict V.ι)
    (r s : (Γ(X,U))ˣ)
    (ha : A.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection A V a₁) =
      (↑r : Γ(X,U)) • ambientCompatibleFrameSection A U a₀)
    (hb : B.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection B V b₁) =
      (↑s : Γ(X,U)) • ambientCompatibleFrameSection B U b₀) :
    (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE h).op (nativeLinearHomFrameSection A B V a₁ b₁) =
      (↑(r⁻¹*s) : Γ(X,U)) • nativeLinearHomFrameSection A B U a₀ b₀ := by
  have ha' := ha.trans (congrArg ((↑r : Γ(X,U)) • ·)
    (native_section_identity_restriction A U (ambientCompatibleFrameSection A U a₀)).symm)
  have hb' := hb.trans (congrArg ((↑s : Γ(X,U)) • ·)
    (native_section_identity_restriction B U (ambientCompatibleFrameSection B U b₀)).symm)
  exact (actual_native_Hom_ambient_section_transition A B le_rfl h a₀ a₁ b₀ b₁ r s ha' hb').trans
    (congrArg ((↑(r⁻¹*s) : Γ(X,U)) • ·) (native_section_identity_restriction
      (nativeLinearHomModuleSheaf A B) U (nativeLinearHomFrameSection A B U a₀ b₀)))

end EPI.ActualNativeAmbientFrameRestrictionToChosenFrame
