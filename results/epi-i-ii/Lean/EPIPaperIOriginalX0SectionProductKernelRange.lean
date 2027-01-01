import EPISchemeActualIdealTimesModuleClosedKernel
import EPIPaperIOriginalX0FramedIdealRangeDischarge

/-! On the same actual X₀ chart, the sheafified product contains the
entire original closed kernel, not just its presheaf frame multiples. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SectionProductKernelRange

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0ClosedFrameSubopen (frameOn nativeClosedUnit)
open EPIPaperI.OriginalX0FramedIdealRange (framedIdealLin)
open EPIPaperI.OriginalX0FramedIdealRangeDischarge
open EPI.SchemeActualIdealTimesModule
open EPI.SchemeActualIdealTimesModuleClosedKernel (nativeSectionRange product_inclusion_range_le_closedKernel)

universe u

private theorem mem_nativeSectionRange_of_app {Y : Scheme.{u}} {P Q : Y.Modules}
    (j : P ⟶ Q) (U : Y.Opens) {s : Γ(P, U)} {z : Γ(Q, U)}
    (h : Scheme.Modules.Hom.app (X := Y) j U s = z) : z ∈ nativeSectionRange j U :=
  LinearMap.mem_range.mpr ⟨s, (Scheme.Modules.Hom.appₗ_apply j U s).trans h⟩

variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Use the mathematically specified original X₀ frame on the very
same pullback of the original plane twist. -/
theorem same_original_sectionProduct_range_on_X₀
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    nativeSectionRange (inclusion J (pulledTwist π D)) U =
      ((nativeClosedUnit π J D).appₗ U).ker := by
  refine le_antisymm (product_inclusion_range_le_closedKernel J (pulledTwist π D) U) ?_
  intro z hz
  have hFrame := (actual_original_framedIdeal_injective_and_range π J D U hU).2
  have hr : z ∈ LinearMap.range (framedIdealLin π J D U hU) := hFrame.symm ▸ hz
  obtain ⟨s, hs⟩ := LinearMap.mem_range.mp hr
  let a : Γ(Y, U) := (J.sheafι.appₗ U) s
  have hCoeff : a = Scheme.Modules.Hom.app (X := Y) J.sheafι U s :=
    Scheme.Modules.Hom.appₗ_apply J.sheafι U s
  have ha : a ∈ J.sections U := hCoeff.symm ▸ J.sheafι_app_mem U s
  have hValue : (a • frameOn π D U hU : Γ(pulledTwist π D, U)) = z := hs
  obtain ⟨t, ht⟩ := lift_product J (pulledTwist π D) U a ha (frameOn π D U hU)
  exact mem_nativeSectionRange_of_app (inclusion J (pulledTwist π D)) U (ht.trans hValue)

end EPIPaperI.OriginalX0SectionProductKernelRange
