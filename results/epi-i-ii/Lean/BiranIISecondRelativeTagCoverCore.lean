import BiranIIOriginalFirstCenterRelativeIndex
import Mathlib.AlgebraicGeometry.RelativeGluing

namespace BiranII.SecondRelativeTagCover
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalFirstCenterRelativeIndex
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ι : Type w} (U : ι → X.Opens) (W : X.Opens)

/-- Real open inclusions for an already verified marked/off-support cover. -/
def tagOpenCover (hCover : W ⊔ (⨆ a, U a) = ⊤) : X.OpenCover.{max u w} :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (FirstCenterTag U W)
    (fun a => a.baseOpen.toScheme) (fun a => a.baseOpen.ι)
    (by
      intro x
      have hx : x ∈ W ⊔ (⨆ a, U a) :=
        hCover.ge (show x ∈ (⊤ : X.Opens) from trivial)
      rcases TopologicalSpace.Opens.mem_sup.mp hx with hx | hx
      · exact ⟨FirstCenterTag.off (U := U) (W := W) W le_rfl, ⟨x, hx⟩, rfl⟩
      · obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨FirstCenterTag.marked (U := U) (W := W) a, ⟨x, ha⟩, rfl⟩)
    (fun _ => inferInstance)

theorem tagOpenCover_map (hCover : W ⊔ (⨆ a, U a) = ⊤) (a : FirstCenterTag U W) :
    (tagOpenCover U W hCover).f a = a.baseOpen.ι := rfl

end
end BiranII.SecondRelativeTagCover
