import EPISchemeActualIdealTimesModuleClosedKernel

/-! The constructed canonical J·M inclusion already supplies the whole
native kernel range on the actual support complement. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeActualIdealTimesModuleOffSupport

open EPI.SchemeActualIdealTimesModule
open EPI.SchemeActualIdealTimesModuleClosedKernel (closedUnit nativeSectionRange product_inclusion_range_le_closedKernel)

universe u

private theorem nativeSectionRange_eq_top_of_surjective {Y : Scheme.{u}} {P Q : Y.Modules}
    (j : P ⟶ Q) (U : Y.Opens) (h : Function.Surjective (Scheme.Modules.Hom.app (X := Y) j U)) :
    nativeSectionRange j U = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro z
  obtain ⟨s, hs⟩ := h z
  exact ⟨s, (Scheme.Modules.Hom.appₗ_apply j U s).trans hs⟩

variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules)

/-- Off support use the same J and M on both sides. The local image is
full because the coefficient one is in the actual J on this open. -/
theorem idealTimesModule_app_injective_and_range_offSupport
    (U : Y.Opens) (hU : U ≤ J.support.compl) :
    Function.Injective (Scheme.Modules.Hom.app (X := Y) (inclusion J M) U) ∧
      nativeSectionRange (inclusion J M) U = ((closedUnit J M).appₗ U).ker := by
  refine ⟨inclusion_app_injective J M U, ?_⟩
  have hRange : nativeSectionRange (inclusion J M) U = ⊤ :=
    nativeSectionRange_eq_top_of_surjective (inclusion J M) U
      (inclusion_app_offSupport_bijective J M U hU).2
  refine le_antisymm (product_inclusion_range_le_closedKernel J M U) ?_
  rw [hRange]
  exact le_top

end EPI.SchemeActualIdealTimesModuleOffSupport
