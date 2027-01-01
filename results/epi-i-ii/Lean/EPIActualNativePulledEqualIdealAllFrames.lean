import EPIActualNativePulledFrameMapSameValue

/-! Choose one actual equality comparison before any generator data is introduced.
After substituting the equal ideal, the same included value gives the same
native section, and its pullback gives the same native generator.
This avoids reducing a specific nested power equality through a large native frame. -/
noncomputable section
namespace EPI.ActualNativePulledIdealGeneratorFrameBasis
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_pulled_equal_ideal_all_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) (h : I=J) :
    ∃ e : (pullback f).obj I.sheaf ≅ (pullback f).obj J.sheaf,
      ∀ (U : Y.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
        (b : O U.toScheme ≅ J.sheaf.restrict U.ι),
        I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a) =
          J.sheafι.app U (ambientCompatibleFrameSection J.sheaf U b) →
        e.hom.app (f⁻¹ᵁ U)
          (ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U)
            (pullbackOpenFrame f U I.sheaf a)) =
        ambientCompatibleFrameSection ((pullback f).obj J.sheaf) (f⁻¹ᵁ U)
          (pullbackOpenFrame f U J.sheaf b) := by
  subst J
  refine ⟨Iso.refl _,?_⟩
  intro U a b hVal
  have h : ambientCompatibleFrameSection I.sheaf U a =
      ambientCompatibleFrameSection I.sheaf U b :=
    I.sheafι_app_injective U hVal
  change ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U)
      (pullbackOpenFrame f U I.sheaf a) =
    ambientCompatibleFrameSection ((pullback f).obj I.sheaf) (f⁻¹ᵁ U)
      (pullbackOpenFrame f U I.sheaf b)
  exact (actual_pullback_open_frame_ambient_section f U I.sheaf a).trans
    ((congrArg (actualNativePullSection f I.sheaf U) h).trans
      (actual_pullback_open_frame_ambient_section f U I.sheaf b).symm)
end EPI.ActualNativePulledIdealGeneratorFrameBasis
