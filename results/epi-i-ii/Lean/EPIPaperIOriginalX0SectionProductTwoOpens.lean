import EPIPaperIOriginalX0SectionProductKernelRange
import EPISchemeActualIdealTimesModuleOffSupport
import EPISchemeNativeKernelSameInclusionTwoOpens

/-! Glue the already compared ranges on two opens of the same original Y, via the same-inclusion
C theorem. No jet rank enters. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SectionProductTwoOpens

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0ClosedFrameSubopen (nativeClosedUnit)
open EPIPaperI.OriginalX0SectionProductKernelRange (same_original_sectionProduct_range_on_X₀)
open EPI.SchemeActualIdealTimesModule (idealTimesModule inclusion inclusion_app_injective)
open EPI.SchemeActualIdealTimesModuleOffSupport
  (idealTimesModule_app_injective_and_range_offSupport)

universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical actual J-product embeds as the genuine closed-unit kernel
on the same original scheme, over the same M, and supplies the unique top
lift of each actual killed section. Only the support-in-chart premise is
needed once both local range comparisons have been proved. -/
theorem original_X₀_product_kernel_iso_and_unique_top_lift
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
    (D : ℕ) (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)) :
    let M := pulledTwist π D
    let P : Y.Modules := (idealTimesModule J M).toSheafOfModules
    let j : P ⟶ M := inclusion J M
    let q := nativeClosedUnit π J D
    (∃ e : P ≅ kernel q, e.hom ≫ kernel.ι q = j) ∧
      ∀ z : Γ(M, (⊤ : Y.Opens)), Scheme.Modules.Hom.app (X := Y) q ⊤ z = 0 ↔
        ∃! s : Γ(P, (⊤ : Y.Opens)), Scheme.Modules.Hom.app (X := Y) j ⊤ s = z := by
  let M := pulledTwist π D
  let P : Y.Modules := (idealTimesModule J M).toSheafOfModules
  let j : P ⟶ M := inclusion J M
  let q := nativeClosedUnit π J D
  let W := chartPreimage π
  have hCover : W ⊔ J.support.compl = (⊤ : Y.Opens) := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ (J.support : Set Y)
    · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inl (hW hx))
    · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inr hx)
  refine EPI.SchemeNativeKernelSameInclusionTwoOpens.actual_kernel_iso_and_top_lifts_of_two_open_ranges
    (Y := Y) j q W J.support.compl hCover ?_ ?_
  · intro T hT
    exact ⟨inclusion_app_injective J M T, same_original_sectionProduct_range_on_X₀ π J D T hT⟩
  · intro T hT
    exact idealTimesModule_app_injective_and_range_offSupport J M T hT

end EPIPaperI.OriginalX0SectionProductTwoOpens
