import EPIActualNativePullbackFrameAmbientSection

/-! Pullback transports the native ambient section transition of
any two actual frames on a smaller common source open, along the
literal coefficient map. This applies also to a closed immersion. -/
noncomputable section
namespace EPI.ActualNativePulledFrameAmbientOverlap
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pulled_frame_ambient_overlap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U V₀ V₁ : Y.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ M.restrict V₀.ι) (e₁ : O V₁.toScheme ≅ M.restrict V₁.ι)
    (r : Γ(Y,U))
    (h : M.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection M V₁ e₁) =
      r • M.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection M V₀ e₀)) :
    ((pullback f).obj M).presheaf.map ((Opens.map f.base).map (homOfLE h₁)).op
      (ambientCompatibleFrameSection ((pullback f).obj M) (f ⁻¹ᵁ V₁) (pullbackOpenFrame f V₁ M e₁)) =
      f.app U r • ((pullback f).obj M).presheaf.map ((Opens.map f.base).map (homOfLE h₀)).op
        (ambientCompatibleFrameSection ((pullback f).obj M) (f ⁻¹ᵁ V₀) (pullbackOpenFrame f V₀ M e₀)) := by
  rw [actual_pullback_open_frame_ambient_section,actual_pullback_open_frame_ambient_section]
  rw [← actualNativePullSection_restrict,← actualNativePullSection_restrict,h,
    actualNativePullSection_mul]

end EPI.ActualNativePulledFrameAmbientOverlap
