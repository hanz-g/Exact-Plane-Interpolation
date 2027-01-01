import EPIActualNativePulledFrameAmbientOverlap
import EPIActualNativePulledIdealGeneratorFrameBasis
import EPIActualIdealPowerNativeTransition

/-! Pullback of actual ideal powers retains the very same generator
transition, even if the image ideal on the closed scheme is zero. -/
noncomputable section
namespace EPI.ActualNativePulledIdealPowerFrameOverlap
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualIdealPowerNativeTransition
open EPI.ActualNativePulledFrameAmbientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualIdealPowerChartFrame {Y : Scheme.{u}} (I : Y.IdealSheafData) (U : Y.affineOpens)
    (g : Γ(Y,U.val)) (hg : IsSMulRegular Γ(Y,U.val) g)
    (hI : I.ideal U = Ideal.span (Set.singleton g)) (n : ℕ) :
    O U.val.toScheme ≅ (I^n).sheaf.restrict U.val.ι :=
  generatorOpenIso (I^n) U (g^n) (hg.pow n) (actual_power_ideal_equation I U g hI n) U.val le_rfl

theorem actual_native_pulled_ideal_power_frame_ambient_overlap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U₀ U₁ : Y.affineOpens) (V : Y.Opens) (h₀ : V ≤ U₀.val) (h₁ : V ≤ U₁.val)
    (g₀ : Γ(Y,U₀.val)) (g₁ : Γ(Y,U₁.val))
    (hr₀ : IsSMulRegular Γ(Y,U₀.val) g₀) (hr₁ : IsSMulRegular Γ(Y,U₁.val) g₁)
    (hI₀ : I.ideal U₀ = Ideal.span (Set.singleton g₀))
    (hI₁ : I.ideal U₁ = Ideal.span (Set.singleton g₁))
    (r : Γ(Y,V)) (n : ℕ)
    (h : Y.presheaf.map (homOfLE h₁).op g₁ = r * Y.presheaf.map (homOfLE h₀).op g₀) :
    let M := (I^n).sheaf
    let P := (pullback f).obj M
    P.presheaf.map ((Opens.map f.base).map (homOfLE h₁)).op
      (ambientCompatibleFrameSection P (f ⁻¹ᵁ U₁.val)
        (pullbackOpenFrame f U₁.val M (actualIdealPowerChartFrame I U₁ g₁ hr₁ hI₁ n))) =
      f.app V (r^n) • P.presheaf.map ((Opens.map f.base).map (homOfLE h₀)).op
        (ambientCompatibleFrameSection P (f ⁻¹ᵁ U₀.val)
          (pullbackOpenFrame f U₀.val M (actualIdealPowerChartFrame I U₀ g₀ hr₀ hI₀ n))) := by
  let M := (I^n).sheaf
  let e₀ := actualIdealPowerChartFrame I U₀ g₀ hr₀ hI₀ n
  let e₁ := actualIdealPowerChartFrame I U₁ g₁ hr₁ hI₁ n
  apply actual_native_pulled_frame_ambient_overlap f M h₀ h₁ e₀ e₁ (r^n)
  have he₀ : ambientCompatibleFrameSection M U₀.val e₀ = actualPowerIdealGeneratorSection I U₀ g₀ hI₀ n :=
    actual_native_generatorOpenIso_ambient_section_eq (I^n) U₀ (g₀^n) (hr₀.pow n)
      (actual_power_ideal_equation I U₀ g₀ hI₀ n)
  have he₁ : ambientCompatibleFrameSection M U₁.val e₁ = actualPowerIdealGeneratorSection I U₁ g₁ hI₁ n :=
    actual_native_generatorOpenIso_ambient_section_eq (I^n) U₁ (g₁^n) (hr₁.pow n)
      (actual_power_ideal_equation I U₁ g₁ hI₁ n)
  rw [he₀,he₁]
  exact actual_power_ideal_generator_transition I U₀ U₁ V h₀ h₁ g₀ g₁ hI₀ hI₁ r n h

end EPI.ActualNativePulledIdealPowerFrameOverlap
