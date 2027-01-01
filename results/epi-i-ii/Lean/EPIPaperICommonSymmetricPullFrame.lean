import EPIPaperICommonLiftPull
import EPIActualNativeSectionFrameRestrictionIdentity

/-! The section of the pulled ambient frame is the original section sent by pullbackSectionsLE, on every subopen. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V L F : X.Modules} {U O : X.Opens}

open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativeSectionSubopenFrame EPI.ActualNativePullbackSections
variable {Y : Scheme.{u}} {W : Y.Opens} (g : Y ⟶ X)


def LineFrame.onPreimage (e : LineFrame V U) : LineFrame ((pullback g).obj V) (g ⁻¹ᵁ U) where
  section₀ := g.pullbackSections V U e.section₀
  frame := by
    let hs := fun Z (i : Z ≤ U) => e.frame Z (homOfLE i)
    let d := frameIso V U e.section₀ hs
    let d' := pullbackOpenFrame g U V d
    have he : ambientCompatibleFrameSection _ _ d' =
        g.pullbackSections V U e.section₀ :=
      (actual_pullback_open_frame_ambient_section g U V d).trans
        (congrArg (actualNativePullSection g V U) (actual_section_frame_ambient_value V U _ hs))
    intro Z i
    rw [← he]
    exact ambientCompatibleFrameSection_bijective _ _ d' Z i.le

def LineFrame.over (e : LineFrame V U) (h : W ≤ g ⁻¹ᵁ U) :
    LineFrame ((pullback g).obj V) W :=
  (e.onPreimage g).restrict (homOfLE h)

theorem LineFrame.over_eq (e : LineFrame V U) (h : W ≤ g ⁻¹ᵁ U) :
    (e.over g h).section₀ = g.pullbackSectionsLE V U W h e.section₀ := rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
